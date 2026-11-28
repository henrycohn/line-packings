module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17549_2_start : Option (Grid 12) := box17549_2_startRows.map Grid.ofRows
private theorem box17549_2_start_eq : (some (angleStart row17549Pattern row17549Cuts (204526754952379, 204896190859312))) = box17549_2_start := by decide +kernel

private def box17549_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_start.bind (run row17549Orientation.signs 8 0x21303210509770952130321097a52130))).map Grid.toRows)
private def box17549_2_gram0_run0 : Option (Grid 12) := box17549_2_gram0_run0Rows.map Grid.ofRows
private theorem box17549_2_gram0_run0_eq : (box17549_2_start.bind (run row17549Orientation.signs 8 0x21303210509770952130321097a52130)) = box17549_2_gram0_run0 := by decide +kernel

private theorem box17549_2_gram0_run : box17549_2_start.bind (run row17549Orientation.signs 8 0x21303210509770952130321097a52130) = box17549_2_gram0_run0 :=
  box17549_2_gram0_run0_eq

private def box17549_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram0_run0 0 0 1 5 (112690954108126) false).map Grid.toRows)
private def box17549_2_gram0_left : Option (Grid 12) := box17549_2_gram0_leftRows.map Grid.ofRows
private theorem box17549_2_gram0_left_eq : splitChild? row17549Orientation.signs box17549_2_gram0_run0 0 0 1 5 (112690954108126) false = box17549_2_gram0_left := by decide +kernel

private def box17549_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram0_run0 0 0 1 5 (112690954108126) true).map Grid.toRows)
private def box17549_2_gram0_right : Option (Grid 12) := box17549_2_gram0_rightRows.map Grid.ofRows
private theorem box17549_2_gram0_right_eq : splitChild? row17549Orientation.signs box17549_2_gram0_run0 0 0 1 5 (112690954108126) true = box17549_2_gram0_right := by decide +kernel

private def box17549_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram0_left.bind (run row17549Orientation.signs 26 0x426521546452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_2_gram1_run0 : Option (Grid 12) := box17549_2_gram1_run0Rows.map Grid.ofRows
private theorem box17549_2_gram1_run0_eq : (box17549_2_gram0_left.bind (run row17549Orientation.signs 26 0x426521546452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_2_gram1_run0 := by decide +kernel

private theorem box17549_2_gram1_run : box17549_2_gram0_left.bind (run row17549Orientation.signs 26 0x426521546452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_2_gram1_run0 :=
  box17549_2_gram1_run0_eq

private def box17549_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram1_run0 0 0 1 2 (69402606457922) false).map Grid.toRows)
private def box17549_2_gram1_left : Option (Grid 12) := box17549_2_gram1_leftRows.map Grid.ofRows
private theorem box17549_2_gram1_left_eq : splitChild? row17549Orientation.signs box17549_2_gram1_run0 0 0 1 2 (69402606457922) false = box17549_2_gram1_left := by decide +kernel

private def box17549_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram1_run0 0 0 1 2 (69402606457922) true).map Grid.toRows)
private def box17549_2_gram1_right : Option (Grid 12) := box17549_2_gram1_rightRows.map Grid.ofRows
private theorem box17549_2_gram1_right_eq : splitChild? row17549Orientation.signs box17549_2_gram1_run0 0 0 1 2 (69402606457922) true = box17549_2_gram1_right := by decide +kernel

private def box17549_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram1_left.bind (run row17549Orientation.signs 32 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052b142b04285b182b1b261b06153415041403185214321402132407120509751b621b67095b08361b280726152b342b14282b1324150414031b521432140213210))).map Grid.toRows)
private def box17549_2_gram2_run0 : Option (Grid 12) := box17549_2_gram2_run0Rows.map Grid.ofRows
private theorem box17549_2_gram2_run0_eq : (box17549_2_gram1_left.bind (run row17549Orientation.signs 32 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052b142b04285b182b1b261b06153415041403185214321402132407120509751b621b67095b08361b280726152b342b14282b1324150414031b521432140213210)) = box17549_2_gram2_run0 := by decide +kernel

private def box17549_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram2_run0.bind (run row17549Orientation.signs 18 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052))).map Grid.toRows)
private def box17549_2_gram2_run32 : Option (Grid 12) := box17549_2_gram2_run32Rows.map Grid.ofRows
private theorem box17549_2_gram2_run32_eq : (box17549_2_gram2_run0.bind (run row17549Orientation.signs 18 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052)) = box17549_2_gram2_run32 := by decide +kernel

private theorem box17549_2_gram2_run : box17549_2_gram1_left.bind (run row17549Orientation.signs 50 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052b142b04285b182b1b261b06153415041403185214321402132407120509751b621b67095b08361b280726152b342b14282b1324150414031b521432140213210) = box17549_2_gram2_run32 :=
  run_from_eq row17549Orientation.signs 32 18 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052b142b04285b182b1b261b06153415041403185214321402132407120509751b621b67095b08361b280726152b342b14282b1324150414031b521432140213210 box17549_2_gram2_run0_eq (box17549_2_gram2_run32_eq)

def box17549_2_gram2 : Tree 12 := .close 50 0xb98398518521b321b96091603240813021b59175b154425361b251b28072b56261526052b142b04285b182b1b261b06153415041403185214321402132407120509751b621b67095b08361b280726152b342b14282b1324150414031b521432140213210
private theorem box17549_2_gram2_checked : box17549_2_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_2_gram2_run (by decide +kernel)

private def box17549_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210))).map Grid.toRows)
private def box17549_2_gram3_run0 : Option (Grid 12) := box17549_2_gram3_run0Rows.map Grid.ofRows
private theorem box17549_2_gram3_run0_eq : (box17549_2_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210)) = box17549_2_gram3_run0 := by decide +kernel

private theorem box17549_2_gram3_run : box17549_2_gram1_right.bind (run row17549Orientation.signs 6 0x652121b661b2615221303210) = box17549_2_gram3_run0 :=
  box17549_2_gram3_run0_eq

def box17549_2_gram3 : Tree 12 := .close 6 0x652121b661b2615221303210
private theorem box17549_2_gram3_checked : box17549_2_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_2_gram3_run (by decide +kernel)

def box17549_2_gram1 : Tree 12 := .split 26 0x426521546452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (69402606457922) box17549_2_gram2 box17549_2_gram3
private theorem box17549_2_gram1_checked : box17549_2_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_2_gram1_run box17549_2_gram1_left_eq box17549_2_gram1_right_eq box17549_2_gram2_checked box17549_2_gram3_checked

private def box17549_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram0_right.bind (run row17549Orientation.signs 27 0x4265b564645264b2426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_2_gram4_run0 : Option (Grid 12) := box17549_2_gram4_run0Rows.map Grid.ofRows
private theorem box17549_2_gram4_run0_eq : (box17549_2_gram0_right.bind (run row17549Orientation.signs 27 0x4265b564645264b2426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_2_gram4_run0 := by decide +kernel

private theorem box17549_2_gram4_run : box17549_2_gram0_right.bind (run row17549Orientation.signs 27 0x4265b564645264b2426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_2_gram4_run0 :=
  box17549_2_gram4_run0_eq

private def box17549_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram4_run0 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box17549_2_gram4_left : Option (Grid 12) := box17549_2_gram4_leftRows.map Grid.ofRows
private theorem box17549_2_gram4_left_eq : splitChild? row17549Orientation.signs box17549_2_gram4_run0 0 0 1 2 (82651442371114) false = box17549_2_gram4_left := by decide +kernel

private def box17549_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram4_run0 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box17549_2_gram4_right : Option (Grid 12) := box17549_2_gram4_rightRows.map Grid.ofRows
private theorem box17549_2_gram4_right_eq : splitChild? row17549Orientation.signs box17549_2_gram4_run0 0 0 1 2 (82651442371114) true = box17549_2_gram4_right := by decide +kernel

private def box17549_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram4_left.bind (run row17549Orientation.signs 10 0x4321324040314321324040314321b14232414021))).map Grid.toRows)
private def box17549_2_gram5_run0 : Option (Grid 12) := box17549_2_gram5_run0Rows.map Grid.ofRows
private theorem box17549_2_gram5_run0_eq : (box17549_2_gram4_left.bind (run row17549Orientation.signs 10 0x4321324040314321324040314321b14232414021)) = box17549_2_gram5_run0 := by decide +kernel

private theorem box17549_2_gram5_run : box17549_2_gram4_left.bind (run row17549Orientation.signs 10 0x4321324040314321324040314321b14232414021) = box17549_2_gram5_run0 :=
  box17549_2_gram5_run0_eq

private def box17549_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram5_run0 0 0 1 5 (158793572483719) false).map Grid.toRows)
private def box17549_2_gram5_left : Option (Grid 12) := box17549_2_gram5_leftRows.map Grid.ofRows
private theorem box17549_2_gram5_left_eq : splitChild? row17549Orientation.signs box17549_2_gram5_run0 0 0 1 5 (158793572483719) false = box17549_2_gram5_left := by decide +kernel

private def box17549_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram5_run0 0 0 1 5 (158793572483719) true).map Grid.toRows)
private def box17549_2_gram5_right : Option (Grid 12) := box17549_2_gram5_rightRows.map Grid.ofRows
private theorem box17549_2_gram5_right_eq : splitChild? row17549Orientation.signs box17549_2_gram5_run0 0 0 1 5 (158793572483719) true = box17549_2_gram5_right := by decide +kernel

private def box17549_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram5_left.bind (run row17549Orientation.signs 18 0x324121303287739582b153415321432121303287b15482b1b5217395b1545341b5215321))).map Grid.toRows)
private def box17549_2_gram6_run0 : Option (Grid 12) := box17549_2_gram6_run0Rows.map Grid.ofRows
private theorem box17549_2_gram6_run0_eq : (box17549_2_gram5_left.bind (run row17549Orientation.signs 18 0x324121303287739582b153415321432121303287b15482b1b5217395b1545341b5215321)) = box17549_2_gram6_run0 := by decide +kernel

private theorem box17549_2_gram6_run : box17549_2_gram5_left.bind (run row17549Orientation.signs 18 0x324121303287739582b153415321432121303287b15482b1b5217395b1545341b5215321) = box17549_2_gram6_run0 :=
  box17549_2_gram6_run0_eq

def box17549_2_gram6 : Tree 12 := .close 18 0x324121303287739582b153415321432121303287b15482b1b5217395b1545341b5215321
private theorem box17549_2_gram6_checked : box17549_2_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box17549_2_gram6_run (by decide +kernel)

private def box17549_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram5_right.bind (run row17549Orientation.signs 27 0x40314321324073b8b79540314321b9603240b083a143b342b042403143213240403143213240b0838072b34282b14031432140212154))).map Grid.toRows)
private def box17549_2_gram7_run0 : Option (Grid 12) := box17549_2_gram7_run0Rows.map Grid.ofRows
private theorem box17549_2_gram7_run0_eq : (box17549_2_gram5_right.bind (run row17549Orientation.signs 27 0x40314321324073b8b79540314321b9603240b083a143b342b042403143213240403143213240b0838072b34282b14031432140212154)) = box17549_2_gram7_run0 := by decide +kernel

private theorem box17549_2_gram7_run : box17549_2_gram5_right.bind (run row17549Orientation.signs 27 0x40314321324073b8b79540314321b9603240b083a143b342b042403143213240403143213240b0838072b34282b14031432140212154) = box17549_2_gram7_run0 :=
  box17549_2_gram7_run0_eq

private def box17549_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram7_run0 0 0 1 2 (52451570953554) false).map Grid.toRows)
private def box17549_2_gram7_left : Option (Grid 12) := box17549_2_gram7_leftRows.map Grid.ofRows
private theorem box17549_2_gram7_left_eq : splitChild? row17549Orientation.signs box17549_2_gram7_run0 0 0 1 2 (52451570953554) false = box17549_2_gram7_left := by decide +kernel

private def box17549_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_2_gram7_run0 0 0 1 2 (52451570953554) true).map Grid.toRows)
private def box17549_2_gram7_right : Option (Grid 12) := box17549_2_gram7_rightRows.map Grid.ofRows
private theorem box17549_2_gram7_right_eq : splitChild? row17549Orientation.signs box17549_2_gram7_run0 0 0 1 2 (52451570953554) true = box17549_2_gram7_right := by decide +kernel

private def box17549_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram7_left.bind (run row17549Orientation.signs 32 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b26452b142514282b1b2614031b321532143214021b96032405310a3952154b0834253b342b1425142b261534132414031b3215321432150214021612051204210))).map Grid.toRows)
private def box17549_2_gram8_run0 : Option (Grid 12) := box17549_2_gram8_run0Rows.map Grid.ofRows
private theorem box17549_2_gram8_run0_eq : (box17549_2_gram7_left.bind (run row17549Orientation.signs 32 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b26452b142514282b1b2614031b321532143214021b96032405310a3952154b0834253b342b1425142b261534132414031b3215321432150214021612051204210)) = box17549_2_gram8_run0 := by decide +kernel

private def box17549_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram8_run0.bind (run row17549Orientation.signs 28 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b2))).map Grid.toRows)
private def box17549_2_gram8_run32 : Option (Grid 12) := box17549_2_gram8_run32Rows.map Grid.ofRows
private theorem box17549_2_gram8_run32_eq : (box17549_2_gram8_run0.bind (run row17549Orientation.signs 28 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b2)) = box17549_2_gram8_run32 := by decide +kernel

private theorem box17549_2_gram8_run : box17549_2_gram7_left.bind (run row17549Orientation.signs 60 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b26452b142514282b1b2614031b321532143214021b96032405310a3952154b0834253b342b1425142b261534132414031b3215321432150214021612051204210) = box17549_2_gram8_run32 :=
  run_from_eq row17549Orientation.signs 32 28 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b26452b142514282b1b2614031b321532143214021b96032405310a3952154b0834253b342b1425142b261534132414031b3215321432150214021612051204210 box17549_2_gram8_run0_eq (box17549_2_gram8_run32_eq)

def box17549_2_gram8 : Tree 12 := .close 60 0x73a5a3957385a375a543a3728532753282b1a241853153214321324042302130532073b83287b795a3957395b56421544253a243a14364b26452b142514282b1b2614031b321532143214021b96032405310a3952154b0834253b342b1425142b261534132414031b3215321432150214021612051204210
private theorem box17549_2_gram8_checked : box17549_2_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box17549_2_gram8_run (by decide +kernel)

private def box17549_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram7_right.bind (run row17549Orientation.signs 32 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732813286b182b18231b021b960852073b8b083b342b142b73273b8a395a09542536152b342b73271328032a341a041b32153214321502140218230532071203210))).map Grid.toRows)
private def box17549_2_gram9_run0 : Option (Grid 12) := box17549_2_gram9_run0Rows.map Grid.ofRows
private theorem box17549_2_gram9_run0_eq : (box17549_2_gram7_right.bind (run row17549Orientation.signs 32 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732813286b182b18231b021b960852073b8b083b342b142b73273b8a395a09542536152b342b73271328032a341a041b32153214321502140218230532071203210)) = box17549_2_gram9_run0 := by decide +kernel

private def box17549_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram9_run0.bind (run row17549Orientation.signs 32 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732))).map Grid.toRows)
private def box17549_2_gram9_run32 : Option (Grid 12) := box17549_2_gram9_run32Rows.map Grid.ofRows
private theorem box17549_2_gram9_run32_eq : (box17549_2_gram9_run0.bind (run row17549Orientation.signs 32 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732)) = box17549_2_gram9_run32 := by decide +kernel

private def box17549_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram9_run32.bind (run row17549Orientation.signs 5 0xba81ba71a86161b0ba90))).map Grid.toRows)
private def box17549_2_gram9_run64 : Option (Grid 12) := box17549_2_gram9_run64Rows.map Grid.ofRows
private theorem box17549_2_gram9_run64_eq : (box17549_2_gram9_run32.bind (run row17549Orientation.signs 5 0xba81ba71a86161b0ba90)) = box17549_2_gram9_run64 := by decide +kernel

private theorem box17549_2_gram9_run : box17549_2_gram7_right.bind (run row17549Orientation.signs 69 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732813286b182b18231b021b960852073b8b083b342b142b73273b8a395a09542536152b342b73271328032a341a041b32153214321502140218230532071203210) = box17549_2_gram9_run64 :=
  run_from_eq row17549Orientation.signs 32 37 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732813286b182b18231b021b960852073b8b083b342b142b73273b8a395a09542536152b342b73271328032a341a041b32153214321502140218230532071203210 box17549_2_gram9_run0_eq (run_from_eq row17549Orientation.signs 32 5 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732 box17549_2_gram9_run32_eq (box17549_2_gram9_run64_eq))

def box17549_2_gram9 : Tree 12 := .close 69 0xba81ba71a86161b0ba90b790a690b960a1b7a0b7b097a875ba7471b270b27082b142853282b1b781b2818271b721539797a571a49753a1437532743273b8a375b732b78173b87182b732813286b182b18231b021b960852073b8b083b342b142b73273b8a395a09542536152b342b73271328032a341a041b32153214321502140218230532071203210
private theorem box17549_2_gram9_checked : box17549_2_gram9.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box17549_2_gram9_run (by decide +kernel)

def box17549_2_gram7 : Tree 12 := .split 27 0x40314321324073b8b79540314321b9603240b083a143b342b042403143213240403143213240b0838072b34282b14031432140212154 1 2 (52451570953554) box17549_2_gram8 box17549_2_gram9
private theorem box17549_2_gram7_checked : box17549_2_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box17549_2_gram7_run box17549_2_gram7_left_eq box17549_2_gram7_right_eq box17549_2_gram8_checked box17549_2_gram9_checked

def box17549_2_gram5 : Tree 12 := .split 10 0x4321324040314321324040314321b14232414021 1 5 (158793572483719) box17549_2_gram6 box17549_2_gram7
private theorem box17549_2_gram5_checked : box17549_2_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_2_gram5_run box17549_2_gram5_left_eq box17549_2_gram5_right_eq box17549_2_gram6_checked box17549_2_gram7_checked

private def box17549_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_2_gram4_right.bind (run row17549Orientation.signs 27 0x217551b421b4759373b2b3827382b1827182b562713282b1b781b281823153212130321071828132713282b182312130532071203210))).map Grid.toRows)
private def box17549_2_gram10_run0 : Option (Grid 12) := box17549_2_gram10_run0Rows.map Grid.ofRows
private theorem box17549_2_gram10_run0_eq : (box17549_2_gram4_right.bind (run row17549Orientation.signs 27 0x217551b421b4759373b2b3827382b1827182b562713282b1b781b281823153212130321071828132713282b182312130532071203210)) = box17549_2_gram10_run0 := by decide +kernel

private theorem box17549_2_gram10_run : box17549_2_gram4_right.bind (run row17549Orientation.signs 27 0x217551b421b4759373b2b3827382b1827182b562713282b1b781b281823153212130321071828132713282b182312130532071203210) = box17549_2_gram10_run0 :=
  box17549_2_gram10_run0_eq

def box17549_2_gram10 : Tree 12 := .close 27 0x217551b421b4759373b2b3827382b1827182b562713282b1b781b281823153212130321071828132713282b182312130532071203210
private theorem box17549_2_gram10_checked : box17549_2_gram10.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_2_gram10_run (by decide +kernel)

def box17549_2_gram4 : Tree 12 := .split 27 0x4265b564645264b2426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (82651442371114) box17549_2_gram5 box17549_2_gram10
private theorem box17549_2_gram4_checked : box17549_2_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_2_gram4_run box17549_2_gram4_left_eq box17549_2_gram4_right_eq box17549_2_gram5_checked box17549_2_gram10_checked

def box17549_2_gram0 : Tree 12 := .split 8 0x21303210509770952130321097a52130 1 5 (112690954108126) box17549_2_gram1 box17549_2_gram4
private theorem box17549_2_gram0_checked : box17549_2_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_2_start = true :=
  Tree.checkToFrom_split_eq box17549_2_gram0_run box17549_2_gram0_left_eq box17549_2_gram0_right_eq box17549_2_gram1_checked box17549_2_gram4_checked

def box17549_2 : CoherenceTree 12 := .box box17549_2_gram0

theorem box17549_2_checked : box17549_2.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17549_2_gram0)
    box17549_2_start_eq box17549_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
