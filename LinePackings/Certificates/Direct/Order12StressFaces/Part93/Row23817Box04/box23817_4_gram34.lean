module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box04.Bounds

/-! # Gram checks for row 23817 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_4_gram34_run : box23817_4_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_4_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_4_gram10_right

private def box23817_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram10_right 0 0 1 2 (80579323770462) false).map Grid.toRows)
private def box23817_4_gram34_left : Option (Grid 12) := box23817_4_gram34_leftRows.map Grid.ofRows
private theorem box23817_4_gram34_left_eq : splitChild? row23817Orientation.signs box23817_4_gram10_right 0 0 1 2 (80579323770462) false = box23817_4_gram34_left := by decide +kernel

private def box23817_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram10_right 0 0 1 2 (80579323770462) true).map Grid.toRows)
private def box23817_4_gram34_right : Option (Grid 12) := box23817_4_gram34_rightRows.map Grid.ofRows
private theorem box23817_4_gram34_right_eq : splitChild? row23817Orientation.signs box23817_4_gram10_right 0 0 1 2 (80579323770462) true = box23817_4_gram34_right := by decide +kernel

private def box23817_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram34_left.bind (run row23817Orientation.signs 29 0x7621716063527621532143214260716021606310321061526052762150217160216060527621b321502121607120215360525021612042103210))).map Grid.toRows)
private def box23817_4_gram35_run0 : Option (Grid 12) := box23817_4_gram35_run0Rows.map Grid.ofRows
private theorem box23817_4_gram35_run0_eq : (box23817_4_gram34_left.bind (run row23817Orientation.signs 29 0x7621716063527621532143214260716021606310321061526052762150217160216060527621b321502121607120215360525021612042103210)) = box23817_4_gram35_run0 := by decide +kernel

private theorem box23817_4_gram35_run : box23817_4_gram34_left.bind (run row23817Orientation.signs 29 0x7621716063527621532143214260716021606310321061526052762150217160216060527621b321502121607120215360525021612042103210) = box23817_4_gram35_run0 :=
  box23817_4_gram35_run0_eq

private def box23817_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram35_run0 0 0 0 7 (186871829005705) false).map Grid.toRows)
private def box23817_4_gram35_left : Option (Grid 12) := box23817_4_gram35_leftRows.map Grid.ofRows
private theorem box23817_4_gram35_left_eq : splitChild? row23817Orientation.signs box23817_4_gram35_run0 0 0 0 7 (186871829005705) false = box23817_4_gram35_left := by decide +kernel

private def box23817_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram35_run0 0 0 0 7 (186871829005705) true).map Grid.toRows)
private def box23817_4_gram35_right : Option (Grid 12) := box23817_4_gram35_rightRows.map Grid.ofRows
private theorem box23817_4_gram35_right_eq : splitChild? row23817Orientation.signs box23817_4_gram35_run0 0 0 0 7 (186871829005705) true = box23817_4_gram35_right := by decide +kernel

private def box23817_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram35_left.bind (run row23817Orientation.signs 5 0x7160b382827176217160))).map Grid.toRows)
private def box23817_4_gram36_run0 : Option (Grid 12) := box23817_4_gram36_run0Rows.map Grid.ofRows
private theorem box23817_4_gram36_run0_eq : (box23817_4_gram35_left.bind (run row23817Orientation.signs 5 0x7160b382827176217160)) = box23817_4_gram36_run0 := by decide +kernel

private theorem box23817_4_gram36_run : box23817_4_gram35_left.bind (run row23817Orientation.signs 5 0x7160b382827176217160) = box23817_4_gram36_run0 :=
  box23817_4_gram36_run0_eq

private def box23817_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram36_run0 0 0 1 2 (66828598277819) false).map Grid.toRows)
private def box23817_4_gram36_left : Option (Grid 12) := box23817_4_gram36_leftRows.map Grid.ofRows
private theorem box23817_4_gram36_left_eq : splitChild? row23817Orientation.signs box23817_4_gram36_run0 0 0 1 2 (66828598277819) false = box23817_4_gram36_left := by decide +kernel

private def box23817_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram36_run0 0 0 1 2 (66828598277819) true).map Grid.toRows)
private def box23817_4_gram36_right : Option (Grid 12) := box23817_4_gram36_rightRows.map Grid.ofRows
private theorem box23817_4_gram36_right_eq : splitChild? row23817Orientation.signs box23817_4_gram36_run0 0 0 1 2 (66828598277819) true = box23817_4_gram36_right := by decide +kernel

private def box23817_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram36_left.bind (run row23817Orientation.signs 32 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261b32173215321432164b0b9604260b1607160216075206310a576a27682b3b263b063b382b36263526052b1328132803282715461325176216321502171206120))).map Grid.toRows)
private def box23817_4_gram37_run0 : Option (Grid 12) := box23817_4_gram37_run0Rows.map Grid.ofRows
private theorem box23817_4_gram37_run0_eq : (box23817_4_gram36_left.bind (run row23817Orientation.signs 32 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261b32173215321432164b0b9604260b1607160216075206310a576a27682b3b263b063b382b36263526052b1328132803282715461325176216321502171206120)) = box23817_4_gram37_run0 := by decide +kernel

private def box23817_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram37_run0.bind (run row23817Orientation.signs 29 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261))).map Grid.toRows)
private def box23817_4_gram37_run32 : Option (Grid 12) := box23817_4_gram37_run32Rows.map Grid.ofRows
private theorem box23817_4_gram37_run32_eq : (box23817_4_gram37_run0.bind (run row23817Orientation.signs 29 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261)) = box23817_4_gram37_run32 := by decide +kernel

private theorem box23817_4_gram37_run : box23817_4_gram36_left.bind (run row23817Orientation.signs 61 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261b32173215321432164b0b9604260b1607160216075206310a576a27682b3b263b063b382b36263526052b1328132803282715461325176216321502171206120) = box23817_4_gram37_run32 :=
  run_from_eq row23817Orientation.signs 32 29 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261b32173215321432164b0b9604260b1607160216075206310a576a27682b3b263b063b382b36263526052b1328132803282715461325176216321502171206120 box23817_4_gram37_run0_eq (box23817_4_gram37_run32_eq)

def box23817_4_gram37 : Tree 12 := .close 61 0xa087a096a895a875a675a584a87498b395b385b384b354b390b380b3b9638053a54384b243b2b382a372a072b532853275328432827174614261b32173215321432164b0b9604260b1607160216075206310a576a27682b3b263b063b382b36263526052b1328132803282715461325176216321502171206120
private theorem box23817_4_gram37_checked : box23817_4_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram37_run (by decide +kernel)

private def box23817_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram36_right.bind (run row23817Orientation.signs 32 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7b963b382b132813282717461b261b0614061762164b09760b382b13281328271b261b0617160b382b362b162635261526052b132813282717621532150213210))).map Grid.toRows)
private def box23817_4_gram38_run0 : Option (Grid 12) := box23817_4_gram38_run0Rows.map Grid.ofRows
private theorem box23817_4_gram38_run0_eq : (box23817_4_gram36_right.bind (run row23817Orientation.signs 32 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7b963b382b132813282717461b261b0614061762164b09760b382b13281328271b261b0617160b382b362b162635261526052b132813282717621532150213210)) = box23817_4_gram38_run0 := by decide +kernel

private def box23817_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram38_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7))).map Grid.toRows)
private def box23817_4_gram38_run32 : Option (Grid 12) := box23817_4_gram38_run32Rows.map Grid.ofRows
private theorem box23817_4_gram38_run32_eq : (box23817_4_gram38_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7)) = box23817_4_gram38_run32 := by decide +kernel

private def box23817_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram38_run32.bind (run row23817Orientation.signs 7 0x74a994a797a4746164b0946074a9))).map Grid.toRows)
private def box23817_4_gram38_run64 : Option (Grid 12) := box23817_4_gram38_run64Rows.map Grid.ofRows
private theorem box23817_4_gram38_run64_eq : (box23817_4_gram38_run32.bind (run row23817Orientation.signs 7 0x74a994a797a4746164b0946074a9)) = box23817_4_gram38_run64 := by decide +kernel

private theorem box23817_4_gram38_run : box23817_4_gram36_right.bind (run row23817Orientation.signs 71 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7b963b382b132813282717461b261b0614061762164b09760b382b13281328271b261b0617160b382b362b162635261526052b132813282717621532150213210) = box23817_4_gram38_run64 :=
  run_from_eq row23817Orientation.signs 32 39 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7b963b382b132813282717461b261b0614061762164b09760b382b13281328271b261b0617160b382b362b162635261526052b132813282717621532150213210 box23817_4_gram38_run0_eq (run_from_eq row23817Orientation.signs 32 7 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7 box23817_4_gram38_run32_eq (box23817_4_gram38_run64_eq))

def box23817_4_gram38 : Tree 12 := .close 71 0x74a994a797a4746164b0946074a994a797a47461b0614061762164b09760946094a797a4b1327461b261b061406194b064b094a797a4b963b382b13282717461b261b061406194b064b0716094a7b963b382b132813282717461b261b0614061762164b09760b382b13281328271b261b0617160b382b362b162635261526052b132813282717621532150213210
private theorem box23817_4_gram38_checked : box23817_4_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram38_run (by decide +kernel)

def box23817_4_gram36 : Tree 12 := .split 5 0x7160b382827176217160 1 2 (66828598277819) box23817_4_gram37 box23817_4_gram38
private theorem box23817_4_gram36_checked : box23817_4_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram36_run box23817_4_gram36_left_eq box23817_4_gram36_right_eq box23817_4_gram37_checked box23817_4_gram38_checked

private def box23817_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram35_right.bind (run row23817Orientation.signs 32 0x74a994a7976597a495b3b953b382b3628271746194b064b0b263b953b253b04343b2b382b362b53281328271b061406164b0b160716063106175b963b263b063b382b182753281328271762173217160))).map Grid.toRows)
private def box23817_4_gram39_run0 : Option (Grid 12) := box23817_4_gram39_run0Rows.map Grid.ofRows
private theorem box23817_4_gram39_run0_eq : (box23817_4_gram35_right.bind (run row23817Orientation.signs 32 0x74a994a7976597a495b3b953b382b3628271746194b064b0b263b953b253b04343b2b382b362b53281328271b061406164b0b160716063106175b963b263b063b382b182753281328271762173217160)) = box23817_4_gram39_run0 := by decide +kernel

private def box23817_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram39_run0.bind (run row23817Orientation.signs 8 0x74a994a7976597a495b3b953b382b362))).map Grid.toRows)
private def box23817_4_gram39_run32 : Option (Grid 12) := box23817_4_gram39_run32Rows.map Grid.ofRows
private theorem box23817_4_gram39_run32_eq : (box23817_4_gram39_run0.bind (run row23817Orientation.signs 8 0x74a994a7976597a495b3b953b382b362)) = box23817_4_gram39_run32 := by decide +kernel

private theorem box23817_4_gram39_run : box23817_4_gram35_right.bind (run row23817Orientation.signs 40 0x74a994a7976597a495b3b953b382b3628271746194b064b0b263b953b253b04343b2b382b362b53281328271b061406164b0b160716063106175b963b263b063b382b182753281328271762173217160) = box23817_4_gram39_run32 :=
  run_from_eq row23817Orientation.signs 32 8 0x74a994a7976597a495b3b953b382b3628271746194b064b0b263b953b253b04343b2b382b362b53281328271b061406164b0b160716063106175b963b263b063b382b182753281328271762173217160 box23817_4_gram39_run0_eq (box23817_4_gram39_run32_eq)

def box23817_4_gram39 : Tree 12 := .close 40 0x74a994a7976597a495b3b953b382b3628271746194b064b0b263b953b253b04343b2b382b362b53281328271b061406164b0b160716063106175b963b263b063b382b182753281328271762173217160
private theorem box23817_4_gram39_checked : box23817_4_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram39_run (by decide +kernel)

def box23817_4_gram35 : Tree 12 := .split 29 0x7621716063527621532143214260716021606310321061526052762150217160216060527621b321502121607120215360525021612042103210 0 7 (186871829005705) box23817_4_gram36 box23817_4_gram39
private theorem box23817_4_gram35_checked : box23817_4_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram35_run box23817_4_gram35_left_eq box23817_4_gram35_right_eq box23817_4_gram36_checked box23817_4_gram39_checked

private def box23817_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram34_right.bind (run row23817Orientation.signs 27 0x42514051b321732153213210b182b362b162b06263526152605282714261502121307120321054612130321061522130321021303210))).map Grid.toRows)
private def box23817_4_gram40_run0 : Option (Grid 12) := box23817_4_gram40_run0Rows.map Grid.ofRows
private theorem box23817_4_gram40_run0_eq : (box23817_4_gram34_right.bind (run row23817Orientation.signs 27 0x42514051b321732153213210b182b362b162b06263526152605282714261502121307120321054612130321061522130321021303210)) = box23817_4_gram40_run0 := by decide +kernel

private theorem box23817_4_gram40_run : box23817_4_gram34_right.bind (run row23817Orientation.signs 27 0x42514051b321732153213210b182b362b162b06263526152605282714261502121307120321054612130321061522130321021303210) = box23817_4_gram40_run0 :=
  box23817_4_gram40_run0_eq

private def box23817_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram40_run0 0 0 0 7 (186871829005705) false).map Grid.toRows)
private def box23817_4_gram40_left : Option (Grid 12) := box23817_4_gram40_leftRows.map Grid.ofRows
private theorem box23817_4_gram40_left_eq : splitChild? row23817Orientation.signs box23817_4_gram40_run0 0 0 0 7 (186871829005705) false = box23817_4_gram40_left := by decide +kernel

private def box23817_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram40_run0 0 0 0 7 (186871829005705) true).map Grid.toRows)
private def box23817_4_gram40_right : Option (Grid 12) := box23817_4_gram40_rightRows.map Grid.ofRows
private theorem box23817_4_gram40_right_eq : splitChild? row23817Orientation.signs box23817_4_gram40_run0 0 0 0 7 (186871829005705) true = box23817_4_gram40_right := by decide +kernel

private def box23817_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram40_left.bind (run row23817Orientation.signs 8 0xb1328132b38275328271732173207120))).map Grid.toRows)
private def box23817_4_gram41_run0 : Option (Grid 12) := box23817_4_gram41_run0Rows.map Grid.ofRows
private theorem box23817_4_gram41_run0_eq : (box23817_4_gram40_left.bind (run row23817Orientation.signs 8 0xb1328132b38275328271732173207120)) = box23817_4_gram41_run0 := by decide +kernel

private theorem box23817_4_gram41_run : box23817_4_gram40_left.bind (run row23817Orientation.signs 8 0xb1328132b38275328271732173207120) = box23817_4_gram41_run0 :=
  box23817_4_gram41_run0_eq

private def box23817_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram41_run0 0 0 1 2 (90250779909041) false).map Grid.toRows)
private def box23817_4_gram41_left : Option (Grid 12) := box23817_4_gram41_leftRows.map Grid.ofRows
private theorem box23817_4_gram41_left_eq : splitChild? row23817Orientation.signs box23817_4_gram41_run0 0 0 1 2 (90250779909041) false = box23817_4_gram41_left := by decide +kernel

private def box23817_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_4_gram41_run0 0 0 1 2 (90250779909041) true).map Grid.toRows)
private def box23817_4_gram41_right : Option (Grid 12) := box23817_4_gram41_rightRows.map Grid.ofRows
private theorem box23817_4_gram41_right_eq : splitChild? row23817Orientation.signs box23817_4_gram41_run0 0 0 1 2 (90250779909041) true = box23817_4_gram41_right := by decide +kernel

private def box23817_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram41_left.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b073b894a7b765b083b9639753b382b362b062635261526052b732b53275328032827174514051542173215321502171203210))).map Grid.toRows)
private def box23817_4_gram42_run0 : Option (Grid 12) := box23817_4_gram42_run0Rows.map Grid.ofRows
private theorem box23817_4_gram42_run0_eq : (box23817_4_gram41_left.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b073b894a7b765b083b9639753b382b362b062635261526052b732b53275328032827174514051542173215321502171203210)) = box23817_4_gram42_run0 := by decide +kernel

private def box23817_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram42_run0.bind (run row23817Orientation.signs 2 0x74a994a7))).map Grid.toRows)
private def box23817_4_gram42_run32 : Option (Grid 12) := box23817_4_gram42_run32Rows.map Grid.ofRows
private theorem box23817_4_gram42_run32_eq : (box23817_4_gram42_run0.bind (run row23817Orientation.signs 2 0x74a994a7)) = box23817_4_gram42_run32 := by decide +kernel

private theorem box23817_4_gram42_run : box23817_4_gram41_left.bind (run row23817Orientation.signs 34 0x74a994a797a4975375327461762194b064b073b894a7b765b083b9639753b382b362b062635261526052b732b53275328032827174514051542173215321502171203210) = box23817_4_gram42_run32 :=
  run_from_eq row23817Orientation.signs 32 2 0x74a994a797a4975375327461762194b064b073b894a7b765b083b9639753b382b362b062635261526052b732b53275328032827174514051542173215321502171203210 box23817_4_gram42_run0_eq (box23817_4_gram42_run32_eq)

def box23817_4_gram42 : Tree 12 := .close 34 0x74a994a797a4975375327461762194b064b073b894a7b765b083b9639753b382b362b062635261526052b732b53275328032827174514051542173215321502171203210
private theorem box23817_4_gram42_checked : box23817_4_gram42.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box23817_4_gram42_run (by decide +kernel)

private def box23817_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram41_right.bind (run row23817Orientation.signs 32 0x97a49753753274617621532194b064b0b96021307120321073b894a7b783b0839753b382b362b062635261526052b732753280328271b2617451405175215421732153215021213071203210))).map Grid.toRows)
private def box23817_4_gram43_run0 : Option (Grid 12) := box23817_4_gram43_run0Rows.map Grid.ofRows
private theorem box23817_4_gram43_run0_eq : (box23817_4_gram41_right.bind (run row23817Orientation.signs 32 0x97a49753753274617621532194b064b0b96021307120321073b894a7b783b0839753b382b362b062635261526052b732753280328271b2617451405175215421732153215021213071203210)) = box23817_4_gram43_run0 := by decide +kernel

private def box23817_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram43_run0.bind (run row23817Orientation.signs 6 0x97a497537532746176215321))).map Grid.toRows)
private def box23817_4_gram43_run32 : Option (Grid 12) := box23817_4_gram43_run32Rows.map Grid.ofRows
private theorem box23817_4_gram43_run32_eq : (box23817_4_gram43_run0.bind (run row23817Orientation.signs 6 0x97a497537532746176215321)) = box23817_4_gram43_run32 := by decide +kernel

private theorem box23817_4_gram43_run : box23817_4_gram41_right.bind (run row23817Orientation.signs 38 0x97a49753753274617621532194b064b0b96021307120321073b894a7b783b0839753b382b362b062635261526052b732753280328271b2617451405175215421732153215021213071203210) = box23817_4_gram43_run32 :=
  run_from_eq row23817Orientation.signs 32 6 0x97a49753753274617621532194b064b0b96021307120321073b894a7b783b0839753b382b362b062635261526052b732753280328271b2617451405175215421732153215021213071203210 box23817_4_gram43_run0_eq (box23817_4_gram43_run32_eq)

def box23817_4_gram43 : Tree 12 := .close 38 0x97a49753753274617621532194b064b0b96021307120321073b894a7b783b0839753b382b362b062635261526052b732753280328271b2617451405175215421732153215021213071203210
private theorem box23817_4_gram43_checked : box23817_4_gram43.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram43_run (by decide +kernel)

def box23817_4_gram41 : Tree 12 := .split 8 0xb1328132b38275328271732173207120 1 2 (90250779909041) box23817_4_gram42 box23817_4_gram43
private theorem box23817_4_gram41_checked : box23817_4_gram41.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box23817_4_gram41_run box23817_4_gram41_left_eq box23817_4_gram41_right_eq box23817_4_gram42_checked box23817_4_gram43_checked

private def box23817_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram40_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b13282717461b261b061406164b09760716073b882b390b3b783b083b953b382b732b132803282714061762164b0b960716082b3b083b263b38280328271762173207120))).map Grid.toRows)
private def box23817_4_gram44_run0 : Option (Grid 12) := box23817_4_gram44_run0Rows.map Grid.ofRows
private theorem box23817_4_gram44_run0_eq : (box23817_4_gram40_right.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b13282717461b261b061406164b09760716073b882b390b3b783b083b953b382b732b132803282714061762164b0b960716082b3b083b263b38280328271762173207120)) = box23817_4_gram44_run0 := by decide +kernel

private def box23817_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram44_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b1328271))).map Grid.toRows)
private def box23817_4_gram44_run32 : Option (Grid 12) := box23817_4_gram44_run32Rows.map Grid.ofRows
private theorem box23817_4_gram44_run32_eq : (box23817_4_gram44_run0.bind (run row23817Orientation.signs 32 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b1328271)) = box23817_4_gram44_run32 := by decide +kernel

private def box23817_4_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_4_gram44_run32.bind (run row23817Orientation.signs 3 0x74a994a797a4))).map Grid.toRows)
private def box23817_4_gram44_run64 : Option (Grid 12) := box23817_4_gram44_run64Rows.map Grid.ofRows
private theorem box23817_4_gram44_run64_eq : (box23817_4_gram44_run32.bind (run row23817Orientation.signs 3 0x74a994a797a4)) = box23817_4_gram44_run64 := by decide +kernel

private theorem box23817_4_gram44_run : box23817_4_gram40_right.bind (run row23817Orientation.signs 67 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b13282717461b261b061406164b09760716073b882b390b3b783b083b953b382b732b132803282714061762164b0b960716082b3b083b263b38280328271762173207120) = box23817_4_gram44_run64 :=
  run_from_eq row23817Orientation.signs 32 35 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b13282717461b261b061406164b09760716073b882b390b3b783b083b953b382b732b132803282714061762164b0b960716082b3b083b263b38280328271762173207120 box23817_4_gram44_run0_eq (run_from_eq row23817Orientation.signs 32 3 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b1328271 box23817_4_gram44_run32_eq (box23817_4_gram44_run64_eq))

def box23817_4_gram44 : Tree 12 := .close 67 0x74a994a797a4975375327461762194b064b0b96074a973b894a797a490b39753b382b73275327461b261b061406194b064b073b894a797b390b3b783b953b382b732b13282717461b261b061406164b09760716073b882b390b3b783b083b953b382b732b132803282714061762164b0b960716082b3b083b263b38280328271762173207120
private theorem box23817_4_gram44_checked : box23817_4_gram44.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box23817_4_gram44_run (by decide +kernel)

def box23817_4_gram40 : Tree 12 := .split 27 0x42514051b321732153213210b182b362b162b06263526152605282714261502121307120321054612130321061522130321021303210 0 7 (186871829005705) box23817_4_gram41 box23817_4_gram44
private theorem box23817_4_gram40_checked : box23817_4_gram40.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram40_run box23817_4_gram40_left_eq box23817_4_gram40_right_eq box23817_4_gram41_checked box23817_4_gram44_checked

def box23817_4_gram34 : Tree 12 := .split 0 0x0 1 2 (80579323770462) box23817_4_gram35 box23817_4_gram40
theorem box23817_4_gram34_checked : box23817_4_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box23817_4_gram34_run box23817_4_gram34_left_eq box23817_4_gram34_right_eq box23817_4_gram35_checked box23817_4_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
