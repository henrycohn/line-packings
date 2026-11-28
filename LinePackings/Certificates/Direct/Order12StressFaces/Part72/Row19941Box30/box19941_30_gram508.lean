module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram507_left.bind (run row19941Orientation.signs 1 0xb153))).map Grid.toRows)
private def box19941_30_gram508_run0 : Option (Grid 12) := box19941_30_gram508_run0Rows.map Grid.ofRows
private theorem box19941_30_gram508_run0_eq : (box19941_30_gram507_left.bind (run row19941Orientation.signs 1 0xb153)) = box19941_30_gram508_run0 := by decide +kernel

private theorem box19941_30_gram508_run : box19941_30_gram507_left.bind (run row19941Orientation.signs 1 0xb153) = box19941_30_gram508_run0 :=
  box19941_30_gram508_run0_eq

private def box19941_30_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram508_run0 0 0 4 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram508_left : Option (Grid 12) := box19941_30_gram508_leftRows.map Grid.ofRows
private theorem box19941_30_gram508_left_eq : splitChild? row19941Orientation.signs box19941_30_gram508_run0 0 0 4 11 (74785813889194) false = box19941_30_gram508_left := by decide +kernel

private def box19941_30_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram508_run0 0 0 4 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram508_right : Option (Grid 12) := box19941_30_gram508_rightRows.map Grid.ofRows
private theorem box19941_30_gram508_right_eq : splitChild? row19941Orientation.signs box19941_30_gram508_run0 0 0 4 11 (74785813889194) true = box19941_30_gram508_right := by decide +kernel

private def box19941_30_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram508_left.bind (run row19941Orientation.signs 3 0x4231a1b443b1))).map Grid.toRows)
private def box19941_30_gram509_run0 : Option (Grid 12) := box19941_30_gram509_run0Rows.map Grid.ofRows
private theorem box19941_30_gram509_run0_eq : (box19941_30_gram508_left.bind (run row19941Orientation.signs 3 0x4231a1b443b1)) = box19941_30_gram509_run0 := by decide +kernel

private theorem box19941_30_gram509_run : box19941_30_gram508_left.bind (run row19941Orientation.signs 3 0x4231a1b443b1) = box19941_30_gram509_run0 :=
  box19941_30_gram509_run0_eq

private def box19941_30_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram509_run0 0 0 1 11 (150266268054190) false).map Grid.toRows)
private def box19941_30_gram509_left : Option (Grid 12) := box19941_30_gram509_leftRows.map Grid.ofRows
private theorem box19941_30_gram509_left_eq : splitChild? row19941Orientation.signs box19941_30_gram509_run0 0 0 1 11 (150266268054190) false = box19941_30_gram509_left := by decide +kernel

private def box19941_30_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram509_run0 0 0 1 11 (150266268054190) true).map Grid.toRows)
private def box19941_30_gram509_right : Option (Grid 12) := box19941_30_gram509_rightRows.map Grid.ofRows
private theorem box19941_30_gram509_right_eq : splitChild? row19941Orientation.signs box19941_30_gram509_run0 0 0 1 11 (150266268054190) true = box19941_30_gram509_right := by decide +kernel

private def box19941_30_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram509_left.bind (run row19941Orientation.signs 13 0x657161206183603263a7a34181b3a243a5b143b1b051b341b731))).map Grid.toRows)
private def box19941_30_gram510_run0 : Option (Grid 12) := box19941_30_gram510_run0Rows.map Grid.ofRows
private theorem box19941_30_gram510_run0_eq : (box19941_30_gram509_left.bind (run row19941Orientation.signs 13 0x657161206183603263a7a34181b3a243a5b143b1b051b341b731)) = box19941_30_gram510_run0 := by decide +kernel

private theorem box19941_30_gram510_run : box19941_30_gram509_left.bind (run row19941Orientation.signs 13 0x657161206183603263a7a34181b3a243a5b143b1b051b341b731) = box19941_30_gram510_run0 :=
  box19941_30_gram510_run0_eq

private def box19941_30_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram510_run0 0 0 4 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram510_left : Option (Grid 12) := box19941_30_gram510_leftRows.map Grid.ofRows
private theorem box19941_30_gram510_left_eq : splitChild? row19941Orientation.signs box19941_30_gram510_run0 0 0 4 11 (52331092921398) false = box19941_30_gram510_left := by decide +kernel

private def box19941_30_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram510_run0 0 0 4 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram510_right : Option (Grid 12) := box19941_30_gram510_rightRows.map Grid.ofRows
private theorem box19941_30_gram510_right_eq : splitChild? row19941Orientation.signs box19941_30_gram510_run0 0 0 4 11 (52331092921398) true = box19941_30_gram510_right := by decide +kernel

private def box19941_30_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1))).map Grid.toRows)
private def box19941_30_gram511_run0 : Option (Grid 12) := box19941_30_gram511_run0Rows.map Grid.ofRows
private theorem box19941_30_gram511_run0_eq : (box19941_30_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1)) = box19941_30_gram511_run0 := by decide +kernel

private theorem box19941_30_gram511_run : box19941_30_gram510_left.bind (run row19941Orientation.signs 2 0x41a343b1) = box19941_30_gram511_run0 :=
  box19941_30_gram511_run0_eq

def box19941_30_gram511 : Tree 12 := .close 2 0x41a343b1
private theorem box19941_30_gram511_checked : box19941_30_gram511.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram510_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram511_run (by decide +kernel)

private def box19941_30_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram510_right.bind (run row19941Orientation.signs 32 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b0618075ba53ba43bab6a786a750b4a8b387b3a5b381b3b7a380a36183a653a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a5b381b354b1b341))).map Grid.toRows)
private def box19941_30_gram512_run0 : Option (Grid 12) := box19941_30_gram512_run0Rows.map Grid.ofRows
private theorem box19941_30_gram512_run0_eq : (box19941_30_gram510_right.bind (run row19941Orientation.signs 32 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b0618075ba53ba43bab6a786a750b4a8b387b3a5b381b3b7a380a36183a653a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a5b381b354b1b341)) = box19941_30_gram512_run0 := by decide +kernel

private def box19941_30_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram512_run0.bind (run row19941Orientation.signs 20 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b06180))).map Grid.toRows)
private def box19941_30_gram512_run32 : Option (Grid 12) := box19941_30_gram512_run32Rows.map Grid.ofRows
private theorem box19941_30_gram512_run32_eq : (box19941_30_gram512_run0.bind (run row19941Orientation.signs 20 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b06180)) = box19941_30_gram512_run32 := by decide +kernel

private theorem box19941_30_gram512_run : box19941_30_gram510_right.bind (run row19941Orientation.signs 52 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b0618075ba53ba43bab6a786a750b4a8b387b3a5b381b3b7a380a36183a653a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a5b381b354b1b341) = box19941_30_gram512_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b0618075ba53ba43bab6a786a750b4a8b387b3a5b381b3b7a380a36183a653a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a5b381b354b1b341 box19941_30_gram512_run0_eq (box19941_30_gram512_run32_eq)

def box19941_30_gram512 : Tree 12 := .close 52 0xa36263b0b63063b8b6a7a67560b4a5b3b7a3a653a253605265326381b671b341b041403164b0618075ba53ba43bab6a786a750b4a8b387b3a5b381b3b7a380a36183a653a043605265326381b341a341b0415041a531a031403143baa1b4a8b3a5b381b354b1b341
private theorem box19941_30_gram512_checked : box19941_30_gram512.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram510_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram512_run (by decide +kernel)

def box19941_30_gram510 : Tree 12 := .split 13 0x657161206183603263a7a34181b3a243a5b143b1b051b341b731 4 11 (52331092921398) box19941_30_gram511 box19941_30_gram512
private theorem box19941_30_gram510_checked : box19941_30_gram510.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram509_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram510_run box19941_30_gram510_left_eq box19941_30_gram510_right_eq box19941_30_gram511_checked box19941_30_gram512_checked

private def box19941_30_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram509_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram513_run0 : Option (Grid 12) := box19941_30_gram513_run0Rows.map Grid.ofRows
private theorem box19941_30_gram513_run0_eq : (box19941_30_gram509_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram513_run0 := by decide +kernel

private theorem box19941_30_gram513_run : box19941_30_gram509_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram513_run0 :=
  box19941_30_gram513_run0_eq

def box19941_30_gram513 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram513_checked : box19941_30_gram513.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram509_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram513_run (by decide +kernel)

def box19941_30_gram509 : Tree 12 := .split 3 0x4231a1b443b1 1 11 (150266268054190) box19941_30_gram510 box19941_30_gram513
private theorem box19941_30_gram509_checked : box19941_30_gram509.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram508_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram509_run box19941_30_gram509_left_eq box19941_30_gram509_right_eq box19941_30_gram510_checked box19941_30_gram513_checked

private def box19941_30_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram508_right.bind (run row19941Orientation.signs 29 0x615265326381615265326381615265326381615265326381615265326381618381b36571b3416183b153b34181b3b153b251b341b15343b1b341))).map Grid.toRows)
private def box19941_30_gram514_run0 : Option (Grid 12) := box19941_30_gram514_run0Rows.map Grid.ofRows
private theorem box19941_30_gram514_run0_eq : (box19941_30_gram508_right.bind (run row19941Orientation.signs 29 0x615265326381615265326381615265326381615265326381615265326381618381b36571b3416183b153b34181b3b153b251b341b15343b1b341)) = box19941_30_gram514_run0 := by decide +kernel

private theorem box19941_30_gram514_run : box19941_30_gram508_right.bind (run row19941Orientation.signs 29 0x615265326381615265326381615265326381615265326381615265326381618381b36571b3416183b153b34181b3b153b251b341b15343b1b341) = box19941_30_gram514_run0 :=
  box19941_30_gram514_run0_eq

private def box19941_30_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram514_run0 0 0 1 11 (148704628552425) false).map Grid.toRows)
private def box19941_30_gram514_left : Option (Grid 12) := box19941_30_gram514_leftRows.map Grid.ofRows
private theorem box19941_30_gram514_left_eq : splitChild? row19941Orientation.signs box19941_30_gram514_run0 0 0 1 11 (148704628552425) false = box19941_30_gram514_left := by decide +kernel

private def box19941_30_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram514_run0 0 0 1 11 (148704628552425) true).map Grid.toRows)
private def box19941_30_gram514_right : Option (Grid 12) := box19941_30_gram514_rightRows.map Grid.ofRows
private theorem box19941_30_gram514_right_eq : splitChild? row19941Orientation.signs box19941_30_gram514_run0 0 0 1 11 (148704628552425) true = box19941_30_gram514_right := by decide +kernel

private def box19941_30_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram514_left.bind (run row19941Orientation.signs 32 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532978143ba63b8b6a787b381b3b653a6536532b34163b8a3b791a4a974a5b3b653b6324351b34174baa3b7a5b4a1b4b253653254b143b16381b671b051b341b731))).map Grid.toRows)
private def box19941_30_gram515_run0 : Option (Grid 12) := box19941_30_gram515_run0Rows.map Grid.ofRows
private theorem box19941_30_gram515_run0_eq : (box19941_30_gram514_left.bind (run row19941Orientation.signs 32 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532978143ba63b8b6a787b381b3b653a6536532b34163b8a3b791a4a974a5b3b653b6324351b34174baa3b7a5b4a1b4b253653254b143b16381b671b051b341b731)) = box19941_30_gram515_run0 := by decide +kernel

private def box19941_30_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram515_run0.bind (run row19941Orientation.signs 25 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532))).map Grid.toRows)
private def box19941_30_gram515_run32 : Option (Grid 12) := box19941_30_gram515_run32Rows.map Grid.ofRows
private theorem box19941_30_gram515_run32_eq : (box19941_30_gram515_run0.bind (run row19941Orientation.signs 25 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532)) = box19941_30_gram515_run32 := by decide +kernel

private theorem box19941_30_gram515_run : box19941_30_gram514_left.bind (run row19941Orientation.signs 57 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532978143ba63b8b6a787b381b3b653a6536532b34163b8a3b791a4a974a5b3b653b6324351b34174baa3b7a5b4a1b4b253653254b143b16381b671b051b341b731) = box19941_30_gram515_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532978143ba63b8b6a787b381b3b653a6536532b34163b8a3b791a4a974a5b3b653b6324351b34174baa3b7a5b4a1b4b253653254b143b16381b671b051b341b731 box19941_30_gram515_run0_eq (box19941_30_gram515_run32_eq)

private def box19941_30_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram515_run32 0 0 4 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram515_left : Option (Grid 12) := box19941_30_gram515_leftRows.map Grid.ofRows
private theorem box19941_30_gram515_left_eq : splitChild? row19941Orientation.signs box19941_30_gram515_run32 0 0 4 11 (97240534856990) false = box19941_30_gram515_left := by decide +kernel

private def box19941_30_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram515_run32 0 0 4 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram515_right : Option (Grid 12) := box19941_30_gram515_rightRows.map Grid.ofRows
private theorem box19941_30_gram515_right_eq : splitChild? row19941Orientation.signs box19941_30_gram515_run32 0 0 4 11 (97240534856990) true = box19941_30_gram515_right := by decide +kernel

private def box19941_30_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram515_left.bind (run row19941Orientation.signs 23 0xa043a36263ba63b8a365a6b3a5b3a2b3a263b653b2536532b341a34143ba63b8a276a1b4a6b3b65343b17261b341))).map Grid.toRows)
private def box19941_30_gram516_run0 : Option (Grid 12) := box19941_30_gram516_run0Rows.map Grid.ofRows
private theorem box19941_30_gram516_run0_eq : (box19941_30_gram515_left.bind (run row19941Orientation.signs 23 0xa043a36263ba63b8a365a6b3a5b3a2b3a263b653b2536532b341a34143ba63b8a276a1b4a6b3b65343b17261b341)) = box19941_30_gram516_run0 := by decide +kernel

private theorem box19941_30_gram516_run : box19941_30_gram515_left.bind (run row19941Orientation.signs 23 0xa043a36263ba63b8a365a6b3a5b3a2b3a263b653b2536532b341a34143ba63b8a276a1b4a6b3b65343b17261b341) = box19941_30_gram516_run0 :=
  box19941_30_gram516_run0_eq

def box19941_30_gram516 : Tree 12 := .close 23 0xa043a36263ba63b8a365a6b3a5b3a2b3a263b653b2536532b341a34143ba63b8a276a1b4a6b3b65343b17261b341
private theorem box19941_30_gram516_checked : box19941_30_gram516.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram515_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram516_run (by decide +kernel)

private def box19941_30_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram515_right.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4917492b3b653b253653264b1908193719761b341904193b863b861b561b4b974a974917460b3b263b653653264b1435174ba63b8a9b461b4b653653264b154b1))).map Grid.toRows)
private def box19941_30_gram517_run0 : Option (Grid 12) := box19941_30_gram517_run0Rows.map Grid.ofRows
private theorem box19941_30_gram517_run0_eq : (box19941_30_gram515_right.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4917492b3b653b253653264b1908193719761b341904193b863b861b561b4b974a974917460b3b263b653653264b1435174ba63b8a9b461b4b653653264b154b1)) = box19941_30_gram517_run0 := by decide +kernel

private def box19941_30_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram517_run0.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4))).map Grid.toRows)
private def box19941_30_gram517_run32 : Option (Grid 12) := box19941_30_gram517_run32Rows.map Grid.ofRows
private theorem box19941_30_gram517_run32_eq : (box19941_30_gram517_run0.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4)) = box19941_30_gram517_run32 := by decide +kernel

private def box19941_30_gram517_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram517_run32.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253))).map Grid.toRows)
private def box19941_30_gram517_run64 : Option (Grid 12) := box19941_30_gram517_run64Rows.map Grid.ofRows
private theorem box19941_30_gram517_run64_eq : (box19941_30_gram517_run32.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253)) = box19941_30_gram517_run64 := by decide +kernel

private def box19941_30_gram517_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram517_run64.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b15021))).map Grid.toRows)
private def box19941_30_gram517_run96 : Option (Grid 12) := box19941_30_gram517_run96Rows.map Grid.ofRows
private theorem box19941_30_gram517_run96_eq : (box19941_30_gram517_run64.bind (run row19941Orientation.signs 32 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b15021)) = box19941_30_gram517_run96 := by decide +kernel

private def box19941_30_gram517_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram517_run96.bind (run row19941Orientation.signs 4 0xa043a362a6324351))).map Grid.toRows)
private def box19941_30_gram517_run128 : Option (Grid 12) := box19941_30_gram517_run128Rows.map Grid.ofRows
private theorem box19941_30_gram517_run128_eq : (box19941_30_gram517_run96.bind (run row19941Orientation.signs 4 0xa043a362a6324351)) = box19941_30_gram517_run128 := by decide +kernel

private theorem box19941_30_gram517_run : box19941_30_gram515_right.bind (run row19941Orientation.signs 132 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4917492b3b653b253653264b1908193719761b341904193b863b861b561b4b974a974917460b3b263b653653264b1435174ba63b8a9b461b4b653653264b154b1) = box19941_30_gram517_run128 :=
  run_from_eq row19941Orientation.signs 32 100 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4917492b3b653b253653264b1908193719761b341904193b863b861b561b4b974a974917460b3b263b653653264b1435174ba63b8a9b461b4b653653264b154b1 box19941_30_gram517_run0_eq (run_from_eq row19941Orientation.signs 32 68 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4 box19941_30_gram517_run32_eq (run_from_eq row19941Orientation.signs 32 36 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b253 box19941_30_gram517_run64_eq (run_from_eq row19941Orientation.signs 32 4 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b15021 box19941_30_gram517_run96_eq (box19941_30_gram517_run128_eq))))

def box19941_30_gram517 : Tree 12 := .close 132 0xa043a362a6324351321063ba63b8a296219661b5a36561b49174a6b3a5b3a2b3b653b2535362653264b197402130321063b86497219661b561b49174b65390626052653264b1502192b097402130321063b86497a296219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b49174b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b19761b03140312130321043ba63b8a3b7219661b561b4917492b3b653b253653264b1908193719761b341904193b863b861b561b4b974a974917460b3b263b653653264b1435174ba63b8a9b461b4b653653264b154b1
private theorem box19941_30_gram517_checked : box19941_30_gram517.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram515_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram517_run (by decide +kernel)

def box19941_30_gram515 : Tree 12 := .split 57 0x63b861b5b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6536532978143ba63b8b6a787b381b3b653a6536532b34163b8a3b791a4a974a5b3b653b6324351b34174baa3b7a5b4a1b4b253653254b143b16381b671b051b341b731 4 11 (97240534856990) box19941_30_gram516 box19941_30_gram517
private theorem box19941_30_gram515_checked : box19941_30_gram515.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram514_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram515_run box19941_30_gram515_left_eq box19941_30_gram515_right_eq box19941_30_gram516_checked box19941_30_gram517_checked

private def box19941_30_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram514_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram518_run0 : Option (Grid 12) := box19941_30_gram518_run0Rows.map Grid.ofRows
private theorem box19941_30_gram518_run0_eq : (box19941_30_gram514_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram518_run0 := by decide +kernel

private theorem box19941_30_gram518_run : box19941_30_gram514_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram518_run0 :=
  box19941_30_gram518_run0_eq

def box19941_30_gram518 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram518_checked : box19941_30_gram518.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram514_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram518_run (by decide +kernel)

def box19941_30_gram514 : Tree 12 := .split 29 0x615265326381615265326381615265326381615265326381615265326381618381b36571b3416183b153b34181b3b153b251b341b15343b1b341 1 11 (148704628552425) box19941_30_gram515 box19941_30_gram518
private theorem box19941_30_gram514_checked : box19941_30_gram514.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram508_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram514_run box19941_30_gram514_left_eq box19941_30_gram514_right_eq box19941_30_gram515_checked box19941_30_gram518_checked

def box19941_30_gram508 : Tree 12 := .split 1 0xb153 4 11 (74785813889194) box19941_30_gram509 box19941_30_gram514
theorem box19941_30_gram508_checked : box19941_30_gram508.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram507_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram508_run box19941_30_gram508_left_eq box19941_30_gram508_right_eq box19941_30_gram509_checked box19941_30_gram514_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
