module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17629_4_start : Option (Grid 12) := box17629_4_startRows.map Grid.ofRows
private theorem box17629_4_start_eq : (some (angleStart row17629Pattern row17629Cuts (206004498580110, 206373934487043))) = box17629_4_start := by decide +kernel

private def box17629_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_start.bind (run row17629Orientation.signs 32 0x738571a4536451646193914376b26342534261426042403143219460213060423240403143212130324040314321213032404031432132402130a1854031432132404321432032104265216440b27452b0525142504242b6a87561b4b062))).map Grid.toRows)
private def box17629_4_gram0_run0 : Option (Grid 12) := box17629_4_gram0_run0Rows.map Grid.ofRows
private theorem box17629_4_gram0_run0_eq : (box17629_4_start.bind (run row17629Orientation.signs 32 0x738571a4536451646193914376b26342534261426042403143219460213060423240403143212130324040314321213032404031432132402130a1854031432132404321432032104265216440b27452b0525142504242b6a87561b4b062)) = box17629_4_gram0_run0 := by decide +kernel

private def box17629_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram0_run0.bind (run row17629Orientation.signs 15 0x738571a4536451646193914376b263425342614260424031432194602130))).map Grid.toRows)
private def box17629_4_gram0_run32 : Option (Grid 12) := box17629_4_gram0_run32Rows.map Grid.ofRows
private theorem box17629_4_gram0_run32_eq : (box17629_4_gram0_run0.bind (run row17629Orientation.signs 15 0x738571a4536451646193914376b263425342614260424031432194602130)) = box17629_4_gram0_run32 := by decide +kernel

private theorem box17629_4_gram0_run : box17629_4_start.bind (run row17629Orientation.signs 47 0x738571a4536451646193914376b26342534261426042403143219460213060423240403143212130324040314321213032404031432132402130a1854031432132404321432032104265216440b27452b0525142504242b6a87561b4b062) = box17629_4_gram0_run32 :=
  run_from_eq row17629Orientation.signs 32 15 0x738571a4536451646193914376b26342534261426042403143219460213060423240403143212130324040314321213032404031432132402130a1854031432132404321432032104265216440b27452b0525142504242b6a87561b4b062 box17629_4_gram0_run0_eq (box17629_4_gram0_run32_eq)

private def box17629_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_4_gram0_run32 0 0 4 7 (-133045449553728) false).map Grid.toRows)
private def box17629_4_gram0_left : Option (Grid 12) := box17629_4_gram0_leftRows.map Grid.ofRows
private theorem box17629_4_gram0_left_eq : splitChild? row17629Orientation.signs box17629_4_gram0_run32 0 0 4 7 (-133045449553728) false = box17629_4_gram0_left := by decide +kernel

private def box17629_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_4_gram0_run32 0 0 4 7 (-133045449553728) true).map Grid.toRows)
private def box17629_4_gram0_right : Option (Grid 12) := box17629_4_gram0_rightRows.map Grid.ofRows
private theorem box17629_4_gram0_right_eq : splitChild? row17629Orientation.signs box17629_4_gram0_run32 0 0 4 7 (-133045449553728) true = box17629_4_gram0_right := by decide +kernel

private def box17629_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram0_left.bind (run row17629Orientation.signs 20 0x71a42164b15461939160a1855164619363426142604274324031432191602130b765619391603240))).map Grid.toRows)
private def box17629_4_gram1_run0 : Option (Grid 12) := box17629_4_gram1_run0Rows.map Grid.ofRows
private theorem box17629_4_gram1_run0_eq : (box17629_4_gram0_left.bind (run row17629Orientation.signs 20 0x71a42164b15461939160a1855164619363426142604274324031432191602130b765619391603240)) = box17629_4_gram1_run0 := by decide +kernel

private theorem box17629_4_gram1_run : box17629_4_gram0_left.bind (run row17629Orientation.signs 20 0x71a42164b15461939160a1855164619363426142604274324031432191602130b765619391603240) = box17629_4_gram1_run0 :=
  box17629_4_gram1_run0_eq

private def box17629_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_4_gram1_run0 0 0 4 7 (-164384317190581) false).map Grid.toRows)
private def box17629_4_gram1_left : Option (Grid 12) := box17629_4_gram1_leftRows.map Grid.ofRows
private theorem box17629_4_gram1_left_eq : splitChild? row17629Orientation.signs box17629_4_gram1_run0 0 0 4 7 (-164384317190581) false = box17629_4_gram1_left := by decide +kernel

private def box17629_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_4_gram1_run0 0 0 4 7 (-164384317190581) true).map Grid.toRows)
private def box17629_4_gram1_right : Option (Grid 12) := box17629_4_gram1_rightRows.map Grid.ofRows
private theorem box17629_4_gram1_right_eq : splitChild? row17629Orientation.signs box17629_4_gram1_run0 0 0 4 7 (-164384317190581) true = box17629_4_gram1_right := by decide +kernel

private def box17629_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram1_left.bind (run row17629Orientation.signs 20 0x60434362604232414031213063a943a9a3b8a6b5a875ba747452b7427542b342b781432194603240))).map Grid.toRows)
private def box17629_4_gram2_run0 : Option (Grid 12) := box17629_4_gram2_run0Rows.map Grid.ofRows
private theorem box17629_4_gram2_run0_eq : (box17629_4_gram1_left.bind (run row17629Orientation.signs 20 0x60434362604232414031213063a943a9a3b8a6b5a875ba747452b7427542b342b781432194603240)) = box17629_4_gram2_run0 := by decide +kernel

private theorem box17629_4_gram2_run : box17629_4_gram1_left.bind (run row17629Orientation.signs 20 0x60434362604232414031213063a943a9a3b8a6b5a875ba747452b7427542b342b781432194603240) = box17629_4_gram2_run0 :=
  box17629_4_gram2_run0_eq

def box17629_4_gram2 : Tree 12 := .close 20 0x60434362604232414031213063a943a9a3b8a6b5a875ba747452b7427542b342b781432194603240
private theorem box17629_4_gram2_checked : box17629_4_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_4_gram2_run (by decide +kernel)

private def box17629_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram1_right.bind (run row17629Orientation.signs 32 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b721b7b79597a45164b1546193a24371b294626142b781b960946091603240213092b6a39571a4ba74536471645164924376426342b042604240314321b9603240))).map Grid.toRows)
private def box17629_4_gram3_run0 : Option (Grid 12) := box17629_4_gram3_run0Rows.map Grid.ofRows
private theorem box17629_4_gram3_run0_eq : (box17629_4_gram1_right.bind (run row17629Orientation.signs 32 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b721b7b79597a45164b1546193a24371b294626142b781b960946091603240213092b6a39571a4ba74536471645164924376426342b042604240314321b9603240)) = box17629_4_gram3_run0 := by decide +kernel

private def box17629_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram3_run0.bind (run row17629Orientation.signs 31 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b7))).map Grid.toRows)
private def box17629_4_gram3_run32 : Option (Grid 12) := box17629_4_gram3_run32Rows.map Grid.ofRows
private theorem box17629_4_gram3_run32_eq : (box17629_4_gram3_run0.bind (run row17629Orientation.signs 31 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b7)) = box17629_4_gram3_run32 := by decide +kernel

private theorem box17629_4_gram3_run : box17629_4_gram1_right.bind (run row17629Orientation.signs 63 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b721b7b79597a45164b1546193a24371b294626142b781b960946091603240213092b6a39571a4ba74536471645164924376426342b042604240314321b9603240) = box17629_4_gram3_run32 :=
  run_from_eq row17629Orientation.signs 32 31 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b721b7b79597a45164b1546193a24371b294626142b781b960946091603240213092b6a39571a4ba74536471645164924376426342b042604240314321b9603240 box17629_4_gram3_run0_eq (box17629_4_gram3_run32_eq)

def box17629_4_gram3 : Tree 12 := .close 63 0xba64ba90a690b960a0b7b097a096a6b5709597a4ba7470b29462b0426042a0b1b7814031b721432121b792b6b9a571a4ba74a174b15471b2a0b22130a1b721b7b79597a45164b1546193a24371b294626142b781b960946091603240213092b6a39571a4ba74536471645164924376426342b042604240314321b9603240
private theorem box17629_4_gram3_checked : box17629_4_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17629_4_gram3_run (by decide +kernel)

def box17629_4_gram1 : Tree 12 := .split 20 0x71a42164b15461939160a1855164619363426142604274324031432191602130b765619391603240 4 7 (-164384317190581) box17629_4_gram2 box17629_4_gram3
private theorem box17629_4_gram1_checked : box17629_4_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_4_gram1_run box17629_4_gram1_left_eq box17629_4_gram1_right_eq box17629_4_gram2_checked box17629_4_gram3_checked

private def box17629_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_4_gram0_right.bind (run row17629Orientation.signs 8 0x71b8b7657164b1546193764274329160))).map Grid.toRows)
private def box17629_4_gram4_run0 : Option (Grid 12) := box17629_4_gram4_run0Rows.map Grid.ofRows
private theorem box17629_4_gram4_run0_eq : (box17629_4_gram0_right.bind (run row17629Orientation.signs 8 0x71b8b7657164b1546193764274329160)) = box17629_4_gram4_run0 := by decide +kernel

private theorem box17629_4_gram4_run : box17629_4_gram0_right.bind (run row17629Orientation.signs 8 0x71b8b7657164b1546193764274329160) = box17629_4_gram4_run0 :=
  box17629_4_gram4_run0_eq

def box17629_4_gram4 : Tree 12 := .close 8 0x71b8b7657164b1546193764274329160
private theorem box17629_4_gram4_checked : box17629_4_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_4_gram4_run (by decide +kernel)

def box17629_4_gram0 : Tree 12 := .split 47 0x738571a4536451646193914376b26342534261426042403143219460213060423240403143212130324040314321213032404031432132402130a1854031432132404321432032104265216440b27452b0525142504242b6a87561b4b062 4 7 (-133045449553728) box17629_4_gram1 box17629_4_gram4
private theorem box17629_4_gram0_checked : box17629_4_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_4_start = true :=
  Tree.checkToFrom_split_eq box17629_4_gram0_run box17629_4_gram0_left_eq box17629_4_gram0_right_eq box17629_4_gram1_checked box17629_4_gram4_checked

def box17629_4 : CoherenceTree 12 := .box box17629_4_gram0

theorem box17629_4_checked : box17629_4.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17629_4_gram0)
    box17629_4_start_eq box17629_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
