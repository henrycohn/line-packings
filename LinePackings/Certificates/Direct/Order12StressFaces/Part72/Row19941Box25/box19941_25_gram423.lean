module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram407_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_25_gram423_run0 : Option (Grid 12) := box19941_25_gram423_run0Rows.map Grid.ofRows
private theorem box19941_25_gram423_run0_eq : (box19941_25_gram407_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_25_gram423_run0 := by decide +kernel

private theorem box19941_25_gram423_run : box19941_25_gram407_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_25_gram423_run0 :=
  box19941_25_gram423_run0_eq

private def box19941_25_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram423_run0 0 0 1 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram423_left : Option (Grid 12) := box19941_25_gram423_leftRows.map Grid.ofRows
private theorem box19941_25_gram423_left_eq : splitChild? row19941Orientation.signs box19941_25_gram423_run0 0 0 1 11 (163226658534249) false = box19941_25_gram423_left := by decide +kernel

private def box19941_25_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram423_run0 0 0 1 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram423_right : Option (Grid 12) := box19941_25_gram423_rightRows.map Grid.ofRows
private theorem box19941_25_gram423_right_eq : splitChild? row19941Orientation.signs box19941_25_gram423_run0 0 0 1 11 (163226658534249) true = box19941_25_gram423_right := by decide +kernel

private def box19941_25_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram423_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram424_run0 : Option (Grid 12) := box19941_25_gram424_run0Rows.map Grid.ofRows
private theorem box19941_25_gram424_run0_eq : (box19941_25_gram423_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram424_run0 := by decide +kernel

private theorem box19941_25_gram424_run : box19941_25_gram423_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram424_run0 :=
  box19941_25_gram424_run0_eq

private def box19941_25_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram424_run0 0 0 4 11 (72498875745468) false).map Grid.toRows)
private def box19941_25_gram424_left : Option (Grid 12) := box19941_25_gram424_leftRows.map Grid.ofRows
private theorem box19941_25_gram424_left_eq : splitChild? row19941Orientation.signs box19941_25_gram424_run0 0 0 4 11 (72498875745468) false = box19941_25_gram424_left := by decide +kernel

private def box19941_25_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram424_run0 0 0 4 11 (72498875745468) true).map Grid.toRows)
private def box19941_25_gram424_right : Option (Grid 12) := box19941_25_gram424_rightRows.map Grid.ofRows
private theorem box19941_25_gram424_right_eq : splitChild? row19941Orientation.signs box19941_25_gram424_run0 0 0 4 11 (72498875745468) true = box19941_25_gram424_right := by decide +kernel

private def box19941_25_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram424_left.bind (run row19941Orientation.signs 32 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a6532153605265326571a351534150416320612075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a341b041a531403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_25_gram425_run0 : Option (Grid 12) := box19941_25_gram425_run0Rows.map Grid.ofRows
private theorem box19941_25_gram425_run0_eq : (box19941_25_gram424_left.bind (run row19941Orientation.signs 32 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a6532153605265326571a351534150416320612075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a341b041a531403143ba43b5a1b454b1)) = box19941_25_gram425_run0 := by decide +kernel

private def box19941_25_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram425_run0.bind (run row19941Orientation.signs 17 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a653215360526532))).map Grid.toRows)
private def box19941_25_gram425_run32 : Option (Grid 12) := box19941_25_gram425_run32Rows.map Grid.ofRows
private theorem box19941_25_gram425_run32_eq : (box19941_25_gram425_run0.bind (run row19941Orientation.signs 17 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a653215360526532)) = box19941_25_gram425_run32 := by decide +kernel

private theorem box19941_25_gram425_run : box19941_25_gram424_left.bind (run row19941Orientation.signs 49 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a6532153605265326571a351534150416320612075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a341b041a531403143ba43b5a1b454b1) = box19941_25_gram425_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a6532153605265326571a351534150416320612075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a341b041a531403143ba43b5a1b454b1 box19941_25_gram425_run0_eq (box19941_25_gram425_run32_eq)

def box19941_25_gram425 : Tree 12 := .close 49 0x31a5a1b4a5b3b45353626320321053ba43ba65a7b4a5b354a5b3a6532153605265326571a351534150416320612075ba54ba43bab4a5b754b354a5b3b7a36052a5327541a341743143b550b4b35454b3a2b3a341b041a531403143ba43b5a1b454b1
private theorem box19941_25_gram425_checked : box19941_25_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram424_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram425_run (by decide +kernel)

private def box19941_25_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram424_right.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_25_gram426_run0 : Option (Grid 12) := box19941_25_gram426_run0Rows.map Grid.ofRows
private theorem box19941_25_gram426_run0_eq : (box19941_25_gram424_right.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_25_gram426_run0 := by decide +kernel

private theorem box19941_25_gram426_run : box19941_25_gram424_right.bind (run row19941Orientation.signs 1 0x54b1) = box19941_25_gram426_run0 :=
  box19941_25_gram426_run0_eq

private def box19941_25_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram426_run0 0 0 3 11 (-53632072365597) false).map Grid.toRows)
private def box19941_25_gram426_left : Option (Grid 12) := box19941_25_gram426_leftRows.map Grid.ofRows
private theorem box19941_25_gram426_left_eq : splitChild? row19941Orientation.signs box19941_25_gram426_run0 0 0 3 11 (-53632072365597) false = box19941_25_gram426_left := by decide +kernel

private def box19941_25_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram426_run0 0 0 3 11 (-53632072365597) true).map Grid.toRows)
private def box19941_25_gram426_right : Option (Grid 12) := box19941_25_gram426_rightRows.map Grid.ofRows
private theorem box19941_25_gram426_right_eq : splitChild? row19941Orientation.signs box19941_25_gram426_run0 0 0 3 11 (-53632072365597) true = box19941_25_gram426_right := by decide +kernel

private def box19941_25_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram426_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_25_gram427_run0 : Option (Grid 12) := box19941_25_gram427_run0Rows.map Grid.ofRows
private theorem box19941_25_gram427_run0_eq : (box19941_25_gram426_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_25_gram427_run0 := by decide +kernel

private theorem box19941_25_gram427_run : box19941_25_gram426_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_25_gram427_run0 :=
  box19941_25_gram427_run0_eq

private def box19941_25_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram427_run0 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram427_left : Option (Grid 12) := box19941_25_gram427_leftRows.map Grid.ofRows
private theorem box19941_25_gram427_left_eq : splitChild? row19941Orientation.signs box19941_25_gram427_run0 0 0 4 11 (95180821442663) false = box19941_25_gram427_left := by decide +kernel

private def box19941_25_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram427_run0 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram427_right : Option (Grid 12) := box19941_25_gram427_rightRows.map Grid.ofRows
private theorem box19941_25_gram427_right_eq : splitChild? row19941Orientation.signs box19941_25_gram427_run0 0 0 4 11 (95180821442663) true = box19941_25_gram427_right := by decide +kernel

private def box19941_25_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram427_left.bind (run row19941Orientation.signs 19 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram428_run0 : Option (Grid 12) := box19941_25_gram428_run0Rows.map Grid.ofRows
private theorem box19941_25_gram428_run0_eq : (box19941_25_gram427_left.bind (run row19941Orientation.signs 19 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1)) = box19941_25_gram428_run0 := by decide +kernel

private theorem box19941_25_gram428_run : box19941_25_gram427_left.bind (run row19941Orientation.signs 19 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1) = box19941_25_gram428_run0 :=
  box19941_25_gram428_run0_eq

private def box19941_25_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram428_run0 0 0 1 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram428_left : Option (Grid 12) := box19941_25_gram428_leftRows.map Grid.ofRows
private theorem box19941_25_gram428_left_eq : splitChild? row19941Orientation.signs box19941_25_gram428_run0 0 0 1 11 (140544712837054) false = box19941_25_gram428_left := by decide +kernel

private def box19941_25_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram428_run0 0 0 1 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram428_right : Option (Grid 12) := box19941_25_gram428_rightRows.map Grid.ofRows
private theorem box19941_25_gram428_right_eq : splitChild? row19941Orientation.signs box19941_25_gram428_run0 0 0 1 11 (140544712837054) true = box19941_25_gram428_right := by decide +kernel

private def box19941_25_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram428_left.bind (run row19941Orientation.signs 28 0x74ba70b46532b730632074a575b470b4605265326571b04150414031b7306320612074a56052435175415041403143b0a5b4b75454b1b051))).map Grid.toRows)
private def box19941_25_gram429_run0 : Option (Grid 12) := box19941_25_gram429_run0Rows.map Grid.ofRows
private theorem box19941_25_gram429_run0_eq : (box19941_25_gram428_left.bind (run row19941Orientation.signs 28 0x74ba70b46532b730632074a575b470b4605265326571b04150414031b7306320612074a56052435175415041403143b0a5b4b75454b1b051)) = box19941_25_gram429_run0 := by decide +kernel

private theorem box19941_25_gram429_run : box19941_25_gram428_left.bind (run row19941Orientation.signs 28 0x74ba70b46532b730632074a575b470b4605265326571b04150414031b7306320612074a56052435175415041403143b0a5b4b75454b1b051) = box19941_25_gram429_run0 :=
  box19941_25_gram429_run0_eq

private def box19941_25_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram429_run0 0 0 3 11 (-66880616372857) false).map Grid.toRows)
private def box19941_25_gram429_left : Option (Grid 12) := box19941_25_gram429_leftRows.map Grid.ofRows
private theorem box19941_25_gram429_left_eq : splitChild? row19941Orientation.signs box19941_25_gram429_run0 0 0 3 11 (-66880616372857) false = box19941_25_gram429_left := by decide +kernel

private def box19941_25_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram429_run0 0 0 3 11 (-66880616372857) true).map Grid.toRows)
private def box19941_25_gram429_right : Option (Grid 12) := box19941_25_gram429_rightRows.map Grid.ofRows
private theorem box19941_25_gram429_right_eq : splitChild? row19941Orientation.signs box19941_25_gram429_run0 0 0 3 11 (-66880616372857) true = box19941_25_gram429_right := by decide +kernel

private def box19941_25_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram429_left.bind (run row19941Orientation.signs 32 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351435175316320321065a7a5b3215353626052a351632065a775b4a5b36052a35174ba65a775b4a5b3a351b730a5b3a653a351b0415041403174ba43baa5b3b730))).map Grid.toRows)
private def box19941_25_gram430_run0 : Option (Grid 12) := box19941_25_gram430_run0Rows.map Grid.ofRows
private theorem box19941_25_gram430_run0_eq : (box19941_25_gram429_left.bind (run row19941Orientation.signs 32 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351435175316320321065a7a5b3215353626052a351632065a775b4a5b36052a35174ba65a775b4a5b3a351b730a5b3a653a351b0415041403174ba43baa5b3b730)) = box19941_25_gram430_run0 := by decide +kernel

private def box19941_25_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram430_run0.bind (run row19941Orientation.signs 22 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351))).map Grid.toRows)
private def box19941_25_gram430_run32 : Option (Grid 12) := box19941_25_gram430_run32Rows.map Grid.ofRows
private theorem box19941_25_gram430_run32_eq : (box19941_25_gram430_run0.bind (run row19941Orientation.signs 22 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351)) = box19941_25_gram430_run32 := by decide +kernel

private theorem box19941_25_gram430_run : box19941_25_gram429_left.bind (run row19941Orientation.signs 54 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351435175316320321065a7a5b3215353626052a351632065a775b4a5b36052a35174ba65a775b4a5b3a351b730a5b3a653a351b0415041403174ba43baa5b3b730) = box19941_25_gram430_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351435175316320321065a7a5b3215353626052a351632065a775b4a5b36052a35174ba65a775b4a5b3a351b730a5b3a653a351b0415041403174ba43baa5b3b730 box19941_25_gram430_run0_eq (box19941_25_gram430_run32_eq)

def box19941_25_gram430 : Tree 12 := .close 54 0x1053536250416320321065a7a5b3215353626052a3517531403121306320321065a7a5b3215353626052a351435175316320321065a7a5b3215353626052a351632065a775b4a5b36052a35174ba65a775b4a5b3a351b730a5b3a653a351b0415041403174ba43baa5b3b730
private theorem box19941_25_gram430_checked : box19941_25_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram429_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram430_run (by decide +kernel)

private def box19941_25_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram429_right.bind (run row19941Orientation.signs 18 0x30626352605253415041403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253))).map Grid.toRows)
private def box19941_25_gram431_run0 : Option (Grid 12) := box19941_25_gram431_run0Rows.map Grid.ofRows
private theorem box19941_25_gram431_run0_eq : (box19941_25_gram429_right.bind (run row19941Orientation.signs 18 0x30626352605253415041403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253)) = box19941_25_gram431_run0 := by decide +kernel

private theorem box19941_25_gram431_run : box19941_25_gram429_right.bind (run row19941Orientation.signs 18 0x30626352605253415041403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253) = box19941_25_gram431_run0 :=
  box19941_25_gram431_run0_eq

def box19941_25_gram431 : Tree 12 := .close 18 0x30626352605253415041403143b0321054ba43ba65a721b575b4a5b3b7a3b083a653b253
private theorem box19941_25_gram431_checked : box19941_25_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram429_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram431_run (by decide +kernel)

def box19941_25_gram429 : Tree 12 := .split 28 0x74ba70b46532b730632074a575b470b4605265326571b04150414031b7306320612074a56052435175415041403143b0a5b4b75454b1b051 3 11 (-66880616372857) box19941_25_gram430 box19941_25_gram431
private theorem box19941_25_gram429_checked : box19941_25_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram428_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram429_run box19941_25_gram429_left_eq box19941_25_gram429_right_eq box19941_25_gram430_checked box19941_25_gram431_checked

private def box19941_25_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram428_right.bind (run row19941Orientation.signs 32 0x32a6327663a5a675637575b4a5b3a2b372b3b7a365a3a653b25365326381a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_25_gram432_run0 : Option (Grid 12) := box19941_25_gram432_run0Rows.map Grid.ofRows
private theorem box19941_25_gram432_run0_eq : (box19941_25_gram428_right.bind (run row19941Orientation.signs 32 0x32a6327663a5a675637575b4a5b3a2b372b3b7a365a3a653b25365326381a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731)) = box19941_25_gram432_run0 := by decide +kernel

private def box19941_25_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram432_run0.bind (run row19941Orientation.signs 4 0x32a6327663a5a675))).map Grid.toRows)
private def box19941_25_gram432_run32 : Option (Grid 12) := box19941_25_gram432_run32Rows.map Grid.ofRows
private theorem box19941_25_gram432_run32_eq : (box19941_25_gram432_run0.bind (run row19941Orientation.signs 4 0x32a6327663a5a675)) = box19941_25_gram432_run32 := by decide +kernel

private theorem box19941_25_gram432_run : box19941_25_gram428_right.bind (run row19941Orientation.signs 36 0x32a6327663a5a675637575b4a5b3a2b372b3b7a365a3a653b25365326381a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731) = box19941_25_gram432_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x32a6327663a5a675637575b4a5b3a2b372b3b7a365a3a653b25365326381a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731 box19941_25_gram432_run0_eq (box19941_25_gram432_run32_eq)

def box19941_25_gram432 : Tree 12 := .close 36 0x32a6327663a5a675637575b4a5b3a2b372b3b7a365a3a653b25365326381a351b3415341a531543132b0612074ba43baa1b4a5b381b3b7a3b253605254b150b1b051b341b041b731
private theorem box19941_25_gram432_checked : box19941_25_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram428_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram432_run (by decide +kernel)

def box19941_25_gram428 : Tree 12 := .split 19 0xa351a5b3a351a5b3a351a5b3a351a5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1 1 11 (140544712837054) box19941_25_gram429 box19941_25_gram432
private theorem box19941_25_gram428_checked : box19941_25_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram427_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram428_run box19941_25_gram428_left_eq box19941_25_gram428_right_eq box19941_25_gram429_checked box19941_25_gram432_checked

private def box19941_25_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram427_right.bind (run row19941Orientation.signs 6 0xa5b3a351435143baa5b4a1b4))).map Grid.toRows)
private def box19941_25_gram433_run0 : Option (Grid 12) := box19941_25_gram433_run0Rows.map Grid.ofRows
private theorem box19941_25_gram433_run0_eq : (box19941_25_gram427_right.bind (run row19941Orientation.signs 6 0xa5b3a351435143baa5b4a1b4)) = box19941_25_gram433_run0 := by decide +kernel

private theorem box19941_25_gram433_run : box19941_25_gram427_right.bind (run row19941Orientation.signs 6 0xa5b3a351435143baa5b4a1b4) = box19941_25_gram433_run0 :=
  box19941_25_gram433_run0_eq

private def box19941_25_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram433_run0 0 0 1 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram433_left : Option (Grid 12) := box19941_25_gram433_leftRows.map Grid.ofRows
private theorem box19941_25_gram433_left_eq : splitChild? row19941Orientation.signs box19941_25_gram433_run0 0 0 1 11 (140544712837054) false = box19941_25_gram433_left := by decide +kernel

private def box19941_25_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram433_run0 0 0 1 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram433_right : Option (Grid 12) := box19941_25_gram433_rightRows.map Grid.ofRows
private theorem box19941_25_gram433_right_eq : splitChild? row19941Orientation.signs box19941_25_gram433_run0 0 0 1 11 (140544712837054) true = box19941_25_gram433_right := by decide +kernel

private def box19941_25_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram433_left.bind (run row19941Orientation.signs 32 0x74bab974917487b39783b74174ba93b8b974b74174bab74174ba87b390629081b74174ba92b39371b741904174ba9174a3549783b74174ba93b891a4b974a97487b3b74174bab73070b474ba43514031b73054b1b051b731))).map Grid.toRows)
private def box19941_25_gram434_run0 : Option (Grid 12) := box19941_25_gram434_run0Rows.map Grid.ofRows
private theorem box19941_25_gram434_run0_eq : (box19941_25_gram433_left.bind (run row19941Orientation.signs 32 0x74bab974917487b39783b74174ba93b8b974b74174bab74174ba87b390629081b74174ba92b39371b741904174ba9174a3549783b74174ba93b891a4b974a97487b3b74174bab73070b474ba43514031b73054b1b051b731)) = box19941_25_gram434_run0 := by decide +kernel

private def box19941_25_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram434_run0.bind (run row19941Orientation.signs 12 0x74bab974917487b39783b74174ba93b8b974b74174bab741))).map Grid.toRows)
private def box19941_25_gram434_run32 : Option (Grid 12) := box19941_25_gram434_run32Rows.map Grid.ofRows
private theorem box19941_25_gram434_run32_eq : (box19941_25_gram434_run0.bind (run row19941Orientation.signs 12 0x74bab974917487b39783b74174ba93b8b974b74174bab741)) = box19941_25_gram434_run32 := by decide +kernel

private theorem box19941_25_gram434_run : box19941_25_gram433_left.bind (run row19941Orientation.signs 44 0x74bab974917487b39783b74174ba93b8b974b74174bab74174ba87b390629081b74174ba92b39371b741904174ba9174a3549783b74174ba93b891a4b974a97487b3b74174bab73070b474ba43514031b73054b1b051b731) = box19941_25_gram434_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x74bab974917487b39783b74174ba93b8b974b74174bab74174ba87b390629081b74174ba92b39371b741904174ba9174a3549783b74174ba93b891a4b974a97487b3b74174bab73070b474ba43514031b73054b1b051b731 box19941_25_gram434_run0_eq (box19941_25_gram434_run32_eq)

private def box19941_25_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram434_run32 0 0 3 11 (-66880616372857) false).map Grid.toRows)
private def box19941_25_gram434_left : Option (Grid 12) := box19941_25_gram434_leftRows.map Grid.ofRows
private theorem box19941_25_gram434_left_eq : splitChild? row19941Orientation.signs box19941_25_gram434_run32 0 0 3 11 (-66880616372857) false = box19941_25_gram434_left := by decide +kernel

private def box19941_25_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram434_run32 0 0 3 11 (-66880616372857) true).map Grid.toRows)
private def box19941_25_gram434_right : Option (Grid 12) := box19941_25_gram434_rightRows.map Grid.ofRows
private theorem box19941_25_gram434_right_eq : splitChild? row19941Orientation.signs box19941_25_gram434_run32 0 0 3 11 (-66880616372857) true = box19941_25_gram434_right := by decide +kernel

private def box19941_25_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram434_left.bind (run row19941Orientation.signs 4 0x74ba81b3b253b741))).map Grid.toRows)
private def box19941_25_gram435_run0 : Option (Grid 12) := box19941_25_gram435_run0Rows.map Grid.ofRows
private theorem box19941_25_gram435_run0_eq : (box19941_25_gram434_left.bind (run row19941Orientation.signs 4 0x74ba81b3b253b741)) = box19941_25_gram435_run0 := by decide +kernel

private theorem box19941_25_gram435_run : box19941_25_gram434_left.bind (run row19941Orientation.signs 4 0x74ba81b3b253b741) = box19941_25_gram435_run0 :=
  box19941_25_gram435_run0_eq

private def box19941_25_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram435_run0 0 0 4 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram435_left : Option (Grid 12) := box19941_25_gram435_leftRows.map Grid.ofRows
private theorem box19941_25_gram435_left_eq : splitChild? row19941Orientation.signs box19941_25_gram435_run0 0 0 4 11 (106521794291261) false = box19941_25_gram435_left := by decide +kernel

private def box19941_25_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram435_run0 0 0 4 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram435_right : Option (Grid 12) := box19941_25_gram435_rightRows.map Grid.ofRows
private theorem box19941_25_gram435_right_eq : splitChild? row19941Orientation.signs box19941_25_gram435_run0 0 0 4 11 (106521794291261) true = box19941_25_gram435_right := by decide +kernel

private def box19941_25_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram435_left.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b06480612074ba93b886a7b974a67491749074a8b387b3a5b3978361536052a3514351b7415041403184b074ba43ba93b863b8a9b4a1b4b97487b3a5b354b142b1b671b741))).map Grid.toRows)
private def box19941_25_gram436_run0 : Option (Grid 12) := box19941_25_gram436_run0Rows.map Grid.ofRows
private theorem box19941_25_gram436_run0_eq : (box19941_25_gram435_left.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b06480612074ba93b886a7b974a67491749074a8b387b3a5b3978361536052a3514351b7415041403184b074ba43ba93b863b8a9b4a1b4b97487b3a5b354b142b1b671b741)) = box19941_25_gram436_run0 := by decide +kernel

private def box19941_25_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram436_run0.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b064806120))).map Grid.toRows)
private def box19941_25_gram436_run32 : Option (Grid 12) := box19941_25_gram436_run32Rows.map Grid.ofRows
private theorem box19941_25_gram436_run32_eq : (box19941_25_gram436_run0.bind (run row19941Orientation.signs 32 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b064806120)) = box19941_25_gram436_run32 := by decide +kernel

private def box19941_25_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram436_run32.bind (run row19941Orientation.signs 24 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3))).map Grid.toRows)
private def box19941_25_gram436_run64 : Option (Grid 12) := box19941_25_gram436_run64Rows.map Grid.ofRows
private theorem box19941_25_gram436_run64_eq : (box19941_25_gram436_run32.bind (run row19941Orientation.signs 24 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3)) = box19941_25_gram436_run64 := by decide +kernel

private theorem box19941_25_gram436_run : box19941_25_gram435_left.bind (run row19941Orientation.signs 88 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b06480612074ba93b886a7b974a67491749074a8b387b3a5b3978361536052a3514351b7415041403184b074ba43ba93b863b8a9b4a1b4b97487b3a5b354b142b1b671b741) = box19941_25_gram436_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b06480612074ba93b886a7b974a67491749074a8b387b3a5b3978361536052a3514351b7415041403184b074ba43ba93b863b8a9b4a1b4b97487b3a5b354b142b1b671b741 box19941_25_gram436_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b064806120 box19941_25_gram436_run32_eq (box19941_25_gram436_run64_eq))

def box19941_25_gram436 : Tree 12 := .close 88 0x32baa276a37575b47294a5b3a2b372b3b2535362a6326391a351974074ba93b865a7a2967296429675b4b9749074a5b3a653615390b2615265326391a351b74192b074ba93b8b97491749074a5b3a2b39783b083807390b261526532879163916571a351b741b041403192b06480612074ba93b886a7b974a67491749074a8b387b3a5b3978361536052a3514351b7415041403184b074ba43ba93b863b8a9b4a1b4b97487b3a5b354b142b1b671b741
private theorem box19941_25_gram436_checked : box19941_25_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram435_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram436_run (by decide +kernel)

private def box19941_25_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram435_right.bind (run row19941Orientation.signs 32 0x21baa296a196a675a9b475b49174a6b3a5b3a2b392b36193b9836152b63265326391a9719371973174ba93b8a3b7b6a7b974a6749174978361526532b74174ba93b863b8a1b4b974b671b741))).map Grid.toRows)
private def box19941_25_gram437_run0 : Option (Grid 12) := box19941_25_gram437_run0Rows.map Grid.ofRows
private theorem box19941_25_gram437_run0_eq : (box19941_25_gram435_right.bind (run row19941Orientation.signs 32 0x21baa296a196a675a9b475b49174a6b3a5b3a2b392b36193b9836152b63265326391a9719371973174ba93b8a3b7b6a7b974a6749174978361526532b74174ba93b863b8a1b4b974b671b741)) = box19941_25_gram437_run0 := by decide +kernel

private def box19941_25_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram437_run0.bind (run row19941Orientation.signs 6 0x21baa296a196a675a9b475b4))).map Grid.toRows)
private def box19941_25_gram437_run32 : Option (Grid 12) := box19941_25_gram437_run32Rows.map Grid.ofRows
private theorem box19941_25_gram437_run32_eq : (box19941_25_gram437_run0.bind (run row19941Orientation.signs 6 0x21baa296a196a675a9b475b4)) = box19941_25_gram437_run32 := by decide +kernel

private theorem box19941_25_gram437_run : box19941_25_gram435_right.bind (run row19941Orientation.signs 38 0x21baa296a196a675a9b475b49174a6b3a5b3a2b392b36193b9836152b63265326391a9719371973174ba93b8a3b7b6a7b974a6749174978361526532b74174ba93b863b8a1b4b974b671b741) = box19941_25_gram437_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x21baa296a196a675a9b475b49174a6b3a5b3a2b392b36193b9836152b63265326391a9719371973174ba93b8a3b7b6a7b974a6749174978361526532b74174ba93b863b8a1b4b974b671b741 box19941_25_gram437_run0_eq (box19941_25_gram437_run32_eq)

def box19941_25_gram437 : Tree 12 := .close 38 0x21baa296a196a675a9b475b49174a6b3a5b3a2b392b36193b9836152b63265326391a9719371973174ba93b8a3b7b6a7b974a6749174978361526532b74174ba93b863b8a1b4b974b671b741
private theorem box19941_25_gram437_checked : box19941_25_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram435_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram437_run (by decide +kernel)

def box19941_25_gram435 : Tree 12 := .split 4 0x74ba81b3b253b741 4 11 (106521794291261) box19941_25_gram436 box19941_25_gram437
private theorem box19941_25_gram435_checked : box19941_25_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram434_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram435_run box19941_25_gram435_left_eq box19941_25_gram435_right_eq box19941_25_gram436_checked box19941_25_gram437_checked

private def box19941_25_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram434_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741))).map Grid.toRows)
private def box19941_25_gram438_run0 : Option (Grid 12) := box19941_25_gram438_run0Rows.map Grid.ofRows
private theorem box19941_25_gram438_run0_eq : (box19941_25_gram434_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741)) = box19941_25_gram438_run0 := by decide +kernel

private theorem box19941_25_gram438_run : box19941_25_gram434_right.bind (run row19941Orientation.signs 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741) = box19941_25_gram438_run0 :=
  box19941_25_gram438_run0_eq

def box19941_25_gram438 : Tree 12 := .close 29 0xa2767294a2b39783a653b2535362653242b1639121306120321074ba93b8729621b5a37575b4b974917487b3a5b392b3b9839783b2539371b741
private theorem box19941_25_gram438_checked : box19941_25_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram438_run (by decide +kernel)

def box19941_25_gram434 : Tree 12 := .split 44 0x74bab974917487b39783b74174ba93b8b974b74174bab74174ba87b390629081b74174ba92b39371b741904174ba9174a3549783b74174ba93b891a4b974a97487b3b74174bab73070b474ba43514031b73054b1b051b731 3 11 (-66880616372857) box19941_25_gram435 box19941_25_gram438
private theorem box19941_25_gram434_checked : box19941_25_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram433_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram434_run box19941_25_gram434_left_eq box19941_25_gram434_right_eq box19941_25_gram435_checked box19941_25_gram438_checked

private def box19941_25_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram433_right.bind (run row19941Orientation.signs 25 0x5362635232b065a775b4a5b3a65365326381b081a351b34143b074ba43baa1b4a5b381b3b083b25354b1a351b051b341b731))).map Grid.toRows)
private def box19941_25_gram439_run0 : Option (Grid 12) := box19941_25_gram439_run0Rows.map Grid.ofRows
private theorem box19941_25_gram439_run0_eq : (box19941_25_gram433_right.bind (run row19941Orientation.signs 25 0x5362635232b065a775b4a5b3a65365326381b081a351b34143b074ba43baa1b4a5b381b3b083b25354b1a351b051b341b731)) = box19941_25_gram439_run0 := by decide +kernel

private theorem box19941_25_gram439_run : box19941_25_gram433_right.bind (run row19941Orientation.signs 25 0x5362635232b065a775b4a5b3a65365326381b081a351b34143b074ba43baa1b4a5b381b3b083b25354b1a351b051b341b731) = box19941_25_gram439_run0 :=
  box19941_25_gram439_run0_eq

def box19941_25_gram439 : Tree 12 := .close 25 0x5362635232b065a775b4a5b3a65365326381b081a351b34143b074ba43baa1b4a5b381b3b083b25354b1a351b051b341b731
private theorem box19941_25_gram439_checked : box19941_25_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram433_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram439_run (by decide +kernel)

def box19941_25_gram433 : Tree 12 := .split 6 0xa5b3a351435143baa5b4a1b4 1 11 (140544712837054) box19941_25_gram434 box19941_25_gram439
private theorem box19941_25_gram433_checked : box19941_25_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram427_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram433_run box19941_25_gram433_left_eq box19941_25_gram433_right_eq box19941_25_gram434_checked box19941_25_gram439_checked

def box19941_25_gram427 : Tree 12 := .split 2 0x708181b3 4 11 (95180821442663) box19941_25_gram428 box19941_25_gram433
private theorem box19941_25_gram427_checked : box19941_25_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram426_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram427_run box19941_25_gram427_left_eq box19941_25_gram427_right_eq box19941_25_gram428_checked box19941_25_gram433_checked

private def box19941_25_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram426_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253))).map Grid.toRows)
private def box19941_25_gram440_run0 : Option (Grid 12) := box19941_25_gram440_run0Rows.map Grid.ofRows
private theorem box19941_25_gram440_run0_eq : (box19941_25_gram426_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253)) = box19941_25_gram440_run0 := by decide +kernel

private theorem box19941_25_gram440_run : box19941_25_gram426_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253) = box19941_25_gram440_run0 :=
  box19941_25_gram440_run0_eq

def box19941_25_gram440 : Tree 12 := .close 13 0xb63163b0b6306130632060b26052b671b72150b4b683b083b253
private theorem box19941_25_gram440_checked : box19941_25_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram426_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram440_run (by decide +kernel)

def box19941_25_gram426 : Tree 12 := .split 1 0x54b1 3 11 (-53632072365597) box19941_25_gram427 box19941_25_gram440
private theorem box19941_25_gram426_checked : box19941_25_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram424_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram426_run box19941_25_gram426_left_eq box19941_25_gram426_right_eq box19941_25_gram427_checked box19941_25_gram440_checked

def box19941_25_gram424 : Tree 12 := .split 1 0xb051 4 11 (72498875745468) box19941_25_gram425 box19941_25_gram426
private theorem box19941_25_gram424_checked : box19941_25_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram423_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram424_run box19941_25_gram424_left_eq box19941_25_gram424_right_eq box19941_25_gram425_checked box19941_25_gram426_checked

private def box19941_25_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram423_right.bind (run row19941Orientation.signs 28 0xb632b68163816180b130b31081b36183b253b6526052653280b150b16381b0818671b051b3418731b13043ba81b3b081b451b351b05181b0))).map Grid.toRows)
private def box19941_25_gram441_run0 : Option (Grid 12) := box19941_25_gram441_run0Rows.map Grid.ofRows
private theorem box19941_25_gram441_run0_eq : (box19941_25_gram423_right.bind (run row19941Orientation.signs 28 0xb632b68163816180b130b31081b36183b253b6526052653280b150b16381b0818671b051b3418731b13043ba81b3b081b451b351b05181b0)) = box19941_25_gram441_run0 := by decide +kernel

private theorem box19941_25_gram441_run : box19941_25_gram423_right.bind (run row19941Orientation.signs 28 0xb632b68163816180b130b31081b36183b253b6526052653280b150b16381b0818671b051b3418731b13043ba81b3b081b451b351b05181b0) = box19941_25_gram441_run0 :=
  box19941_25_gram441_run0_eq

def box19941_25_gram441 : Tree 12 := .close 28 0xb632b68163816180b130b31081b36183b253b6526052653280b150b16381b0818671b051b3418731b13043ba81b3b081b451b351b05181b0
private theorem box19941_25_gram441_checked : box19941_25_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram423_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram441_run (by decide +kernel)

def box19941_25_gram423 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (163226658534249) box19941_25_gram424 box19941_25_gram441
theorem box19941_25_gram423_checked : box19941_25_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram407_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram423_run box19941_25_gram423_left_eq box19941_25_gram423_right_eq box19941_25_gram424_checked box19941_25_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
