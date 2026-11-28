module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30331_5_start : Option (Grid 12) := box30331_5_startRows.map Grid.ofRows
private theorem box30331_5_start_eq : (some (angleStart row30331Pattern row30331Cuts (207482242207841, 207851678114774))) = box30331_5_start := by decide +kernel

private def box30331_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_start.bind (run row30331Orientation.signs 19 0x327064a890a6a8949184719364a992a6a9b481b481b9a9b8a1b491b4749387536372a0726072))).map Grid.toRows)
private def box30331_5_gram0_run0 : Option (Grid 12) := box30331_5_gram0_run0Rows.map Grid.ofRows
private theorem box30331_5_gram0_run0_eq : (box30331_5_start.bind (run row30331Orientation.signs 19 0x327064a890a6a8949184719364a992a6a9b481b481b9a9b8a1b491b4749387536372a0726072)) = box30331_5_gram0_run0 := by decide +kernel

private theorem box30331_5_gram0_run : box30331_5_start.bind (run row30331Orientation.signs 19 0x327064a890a6a8949184719364a992a6a9b481b481b9a9b8a1b491b4749387536372a0726072) = box30331_5_gram0_run0 :=
  box30331_5_gram0_run0_eq

private def box30331_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram0_run0 0 0 4 7 (-80999307435573) false).map Grid.toRows)
private def box30331_5_gram0_left : Option (Grid 12) := box30331_5_gram0_leftRows.map Grid.ofRows
private theorem box30331_5_gram0_left_eq : splitChild? row30331Orientation.signs box30331_5_gram0_run0 0 0 4 7 (-80999307435573) false = box30331_5_gram0_left := by decide +kernel

private def box30331_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram0_run0 0 0 4 7 (-80999307435573) true).map Grid.toRows)
private def box30331_5_gram0_right : Option (Grid 12) := box30331_5_gram0_rightRows.map Grid.ofRows
private theorem box30331_5_gram0_right_eq : splitChild? row30331Orientation.signs box30331_5_gram0_run0 0 0 4 7 (-80999307435573) true = box30331_5_gram0_right := by decide +kernel

private def box30331_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram0_left.bind (run row30331Orientation.signs 3 0x439771b476a4))).map Grid.toRows)
private def box30331_5_gram1_run0 : Option (Grid 12) := box30331_5_gram1_run0Rows.map Grid.ofRows
private theorem box30331_5_gram1_run0_eq : (box30331_5_gram0_left.bind (run row30331Orientation.signs 3 0x439771b476a4)) = box30331_5_gram1_run0 := by decide +kernel

private theorem box30331_5_gram1_run : box30331_5_gram0_left.bind (run row30331Orientation.signs 3 0x439771b476a4) = box30331_5_gram1_run0 :=
  box30331_5_gram1_run0_eq

private def box30331_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram1_run0 0 0 4 7 (-109296101721234) false).map Grid.toRows)
private def box30331_5_gram1_left : Option (Grid 12) := box30331_5_gram1_leftRows.map Grid.ofRows
private theorem box30331_5_gram1_left_eq : splitChild? row30331Orientation.signs box30331_5_gram1_run0 0 0 4 7 (-109296101721234) false = box30331_5_gram1_left := by decide +kernel

private def box30331_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram1_run0 0 0 4 7 (-109296101721234) true).map Grid.toRows)
private def box30331_5_gram1_right : Option (Grid 12) := box30331_5_gram1_rightRows.map Grid.ofRows
private theorem box30331_5_gram1_right_eq : splitChild? row30331Orientation.signs box30331_5_gram1_run0 0 0 4 7 (-109296101721234) true = box30331_5_gram1_right := by decide +kernel

private def box30331_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram1_left.bind (run row30331Orientation.signs 32 0x30988097908790a6708680767083a06380626052a0b1823065a885b7639782973297a58760879276b17587b4a1b4a3946394749371937093b08370835083827387539743b0439043804393b843b876a853b7b17587b471b4b374))).map Grid.toRows)
private def box30331_5_gram2_run0 : Option (Grid 12) := box30331_5_gram2_run0Rows.map Grid.ofRows
private theorem box30331_5_gram2_run0_eq : (box30331_5_gram1_left.bind (run row30331Orientation.signs 32 0x30988097908790a6708680767083a06380626052a0b1823065a885b7639782973297a58760879276b17587b4a1b4a3946394749371937093b08370835083827387539743b0439043804393b843b876a853b7b17587b471b4b374)) = box30331_5_gram2_run0 := by decide +kernel

private def box30331_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram2_run0.bind (run row30331Orientation.signs 13 0x30988097908790a6708680767083a06380626052a0b1823065a8))).map Grid.toRows)
private def box30331_5_gram2_run32 : Option (Grid 12) := box30331_5_gram2_run32Rows.map Grid.ofRows
private theorem box30331_5_gram2_run32_eq : (box30331_5_gram2_run0.bind (run row30331Orientation.signs 13 0x30988097908790a6708680767083a06380626052a0b1823065a8)) = box30331_5_gram2_run32 := by decide +kernel

private theorem box30331_5_gram2_run : box30331_5_gram1_left.bind (run row30331Orientation.signs 45 0x30988097908790a6708680767083a06380626052a0b1823065a885b7639782973297a58760879276b17587b4a1b4a3946394749371937093b08370835083827387539743b0439043804393b843b876a853b7b17587b471b4b374) = box30331_5_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 13 0x30988097908790a6708680767083a06380626052a0b1823065a885b7639782973297a58760879276b17587b4a1b4a3946394749371937093b08370835083827387539743b0439043804393b843b876a853b7b17587b471b4b374 box30331_5_gram2_run0_eq (box30331_5_gram2_run32_eq)

def box30331_5_gram2 : Tree 12 := .close 45 0x30988097908790a6708680767083a06380626052a0b1823065a885b7639782973297a58760879276b17587b4a1b4a3946394749371937093b08370835083827387539743b0439043804393b843b876a853b7b17587b471b4b374
private theorem box30331_5_gram2_checked : box30331_5_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_5_gram2_run (by decide +kernel)

private def box30331_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram1_right.bind (run row30331Orientation.signs 32 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297a29692a480313270312032972197a2969274719370839243803131203297219742a6a27671548273425164a943b876a854b72197b38792a6a9b497b487b4ba74))).map Grid.toRows)
private def box30331_5_gram3_run0 : Option (Grid 12) := box30331_5_gram3_run0Rows.map Grid.ofRows
private theorem box30331_5_gram3_run0_eq : (box30331_5_gram1_right.bind (run row30331Orientation.signs 32 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297a29692a480313270312032972197a2969274719370839243803131203297219742a6a27671548273425164a943b876a854b72197b38792a6a9b497b487b4ba74)) = box30331_5_gram3_run0 := by decide +kernel

private def box30331_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram3_run0.bind (run row30331Orientation.signs 30 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297))).map Grid.toRows)
private def box30331_5_gram3_run32 : Option (Grid 12) := box30331_5_gram3_run32Rows.map Grid.ofRows
private theorem box30331_5_gram3_run32_eq : (box30331_5_gram3_run0.bind (run row30331Orientation.signs 30 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297)) = box30331_5_gram3_run32 := by decide +kernel

private theorem box30331_5_gram3_run : box30331_5_gram1_right.bind (run row30331Orientation.signs 62 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297a29692a480313270312032972197a2969274719370839243803131203297219742a6a27671548273425164a943b876a854b72197b38792a6a9b497b487b4ba74) = box30331_5_gram3_run32 :=
  run_from_eq row30331Orientation.signs 32 30 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297a29692a480313270312032972197a2969274719370839243803131203297219742a6a27671548273425164a943b876a854b72197b38792a6a9b497b487b4ba74 box30331_5_gram3_run0_eq (box30331_5_gram3_run32_eq)

def box30331_5_gram3 : Tree 12 := .close 62 0x432121303120321043b842a7329731972197b38792a6a296a9b497b487b471b492a4ba74715474a24251543131203297a29692a42184823042a78297a29692a480313270312032972197a2969274719370839243803131203297219742a6a27671548273425164a943b876a854b72197b38792a6a9b497b487b4ba74
private theorem box30331_5_gram3_checked : box30331_5_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30331_5_gram3_run (by decide +kernel)

def box30331_5_gram1 : Tree 12 := .split 3 0x439771b476a4 4 7 (-109296101721234) box30331_5_gram2 box30331_5_gram3
private theorem box30331_5_gram1_checked : box30331_5_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_5_gram1_run box30331_5_gram1_left_eq box30331_5_gram1_right_eq box30331_5_gram2_checked box30331_5_gram3_checked

private def box30331_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram0_right.bind (run row30331Orientation.signs 13 0x42a6a28682108073a276827587b48794425154b7219797b471a4))).map Grid.toRows)
private def box30331_5_gram4_run0 : Option (Grid 12) := box30331_5_gram4_run0Rows.map Grid.ofRows
private theorem box30331_5_gram4_run0_eq : (box30331_5_gram0_right.bind (run row30331Orientation.signs 13 0x42a6a28682108073a276827587b48794425154b7219797b471a4)) = box30331_5_gram4_run0 := by decide +kernel

private theorem box30331_5_gram4_run : box30331_5_gram0_right.bind (run row30331Orientation.signs 13 0x42a6a28682108073a276827587b48794425154b7219797b471a4) = box30331_5_gram4_run0 :=
  box30331_5_gram4_run0_eq

private def box30331_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram4_run0 0 0 4 7 (-52702513149912) false).map Grid.toRows)
private def box30331_5_gram4_left : Option (Grid 12) := box30331_5_gram4_leftRows.map Grid.ofRows
private theorem box30331_5_gram4_left_eq : splitChild? row30331Orientation.signs box30331_5_gram4_run0 0 0 4 7 (-52702513149912) false = box30331_5_gram4_left := by decide +kernel

private def box30331_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_5_gram4_run0 0 0 4 7 (-52702513149912) true).map Grid.toRows)
private def box30331_5_gram4_right : Option (Grid 12) := box30331_5_gram4_rightRows.map Grid.ofRows
private theorem box30331_5_gram4_right_eq : splitChild? row30331Orientation.signs box30331_5_gram4_run0 0 0 4 7 (-52702513149912) true = box30331_5_gram4_right := by decide +kernel

private def box30331_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram4_left.bind (run row30331Orientation.signs 17 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba749274))).map Grid.toRows)
private def box30331_5_gram5_run0 : Option (Grid 12) := box30331_5_gram5_run0Rows.map Grid.ofRows
private theorem box30331_5_gram5_run0_eq : (box30331_5_gram4_left.bind (run row30331Orientation.signs 17 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba749274)) = box30331_5_gram5_run0 := by decide +kernel

private theorem box30331_5_gram5_run : box30331_5_gram4_left.bind (run row30331Orientation.signs 17 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba749274) = box30331_5_gram5_run0 :=
  box30331_5_gram5_run0_eq

def box30331_5_gram5 : Tree 12 := .close 17 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba749274
private theorem box30331_5_gram5_checked : box30331_5_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30331_5_gram5_run (by decide +kernel)

private def box30331_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_5_gram4_right.bind (run row30331Orientation.signs 6 0x312032973197219797b471b4))).map Grid.toRows)
private def box30331_5_gram6_run0 : Option (Grid 12) := box30331_5_gram6_run0Rows.map Grid.ofRows
private theorem box30331_5_gram6_run0_eq : (box30331_5_gram4_right.bind (run row30331Orientation.signs 6 0x312032973197219797b471b4)) = box30331_5_gram6_run0 := by decide +kernel

private theorem box30331_5_gram6_run : box30331_5_gram4_right.bind (run row30331Orientation.signs 6 0x312032973197219797b471b4) = box30331_5_gram6_run0 :=
  box30331_5_gram6_run0_eq

def box30331_5_gram6 : Tree 12 := .close 6 0x312032973197219797b471b4
private theorem box30331_5_gram6_checked : box30331_5_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30331_5_gram6_run (by decide +kernel)

def box30331_5_gram4 : Tree 12 := .split 13 0x42a6a28682108073a276827587b48794425154b7219797b471a4 4 7 (-52702513149912) box30331_5_gram5 box30331_5_gram6
private theorem box30331_5_gram4_checked : box30331_5_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_5_gram4_run box30331_5_gram4_left_eq box30331_5_gram4_right_eq box30331_5_gram5_checked box30331_5_gram6_checked

def box30331_5_gram0 : Tree 12 := .split 19 0x327064a890a6a8949184719364a992a6a9b481b481b9a9b8a1b491b4749387536372a0726072 4 7 (-80999307435573) box30331_5_gram1 box30331_5_gram4
private theorem box30331_5_gram0_checked : box30331_5_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_5_start = true :=
  Tree.checkToFrom_split_eq box30331_5_gram0_run box30331_5_gram0_left_eq box30331_5_gram0_right_eq box30331_5_gram1_checked box30331_5_gram4_checked

def box30331_5 : CoherenceTree 12 := .box box30331_5_gram0

theorem box30331_5_checked : box30331_5.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30331_5_gram0)
    box30331_5_start_eq box30331_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
