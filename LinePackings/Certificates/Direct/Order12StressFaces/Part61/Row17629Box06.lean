module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17629_6_start : Option (Grid 12) := box17629_6_startRows.map Grid.ofRows
private theorem box17629_6_start_eq : (some (angleStart row17629Pattern row17629Cuts (206743370393976, 207112806300908))) = box17629_6_start := by decide +kernel

private def box17629_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_start.bind (run row17629Orientation.signs 19 0x40314321324040314321213032404321432032104265216440627452514242b661b476b2b062))).map Grid.toRows)
private def box17629_6_gram0_run0 : Option (Grid 12) := box17629_6_gram0_run0Rows.map Grid.ofRows
private theorem box17629_6_gram0_run0_eq : (box17629_6_start.bind (run row17629Orientation.signs 19 0x40314321324040314321213032404321432032104265216440627452514242b661b476b2b062)) = box17629_6_gram0_run0 := by decide +kernel

private theorem box17629_6_gram0_run : box17629_6_start.bind (run row17629Orientation.signs 19 0x40314321324040314321213032404321432032104265216440627452514242b661b476b2b062) = box17629_6_gram0_run0 :=
  box17629_6_gram0_run0_eq

private def box17629_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram0_run0 0 0 4 7 (-128003383224089) false).map Grid.toRows)
private def box17629_6_gram0_left : Option (Grid 12) := box17629_6_gram0_leftRows.map Grid.ofRows
private theorem box17629_6_gram0_left_eq : splitChild? row17629Orientation.signs box17629_6_gram0_run0 0 0 4 7 (-128003383224089) false = box17629_6_gram0_left := by decide +kernel

private def box17629_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram0_run0 0 0 4 7 (-128003383224089) true).map Grid.toRows)
private def box17629_6_gram0_right : Option (Grid 12) := box17629_6_gram0_rightRows.map Grid.ofRows
private theorem box17629_6_gram0_right_eq : splitChild? row17629Orientation.signs box17629_6_gram0_run0 0 0 4 7 (-128003383224089) true = box17629_6_gram0_right := by decide +kernel

private def box17629_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram0_left.bind (run row17629Orientation.signs 23 0x516461428432213092b694603240604240314321b96021303240b04260424031432121303240b765403143212130))).map Grid.toRows)
private def box17629_6_gram1_run0 : Option (Grid 12) := box17629_6_gram1_run0Rows.map Grid.ofRows
private theorem box17629_6_gram1_run0_eq : (box17629_6_gram0_left.bind (run row17629Orientation.signs 23 0x516461428432213092b694603240604240314321b96021303240b04260424031432121303240b765403143212130)) = box17629_6_gram1_run0 := by decide +kernel

private theorem box17629_6_gram1_run : box17629_6_gram0_left.bind (run row17629Orientation.signs 23 0x516461428432213092b694603240604240314321b96021303240b04260424031432121303240b765403143212130) = box17629_6_gram1_run0 :=
  box17629_6_gram1_run0_eq

private def box17629_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram1_run0 0 0 4 7 (-160771255761026) false).map Grid.toRows)
private def box17629_6_gram1_left : Option (Grid 12) := box17629_6_gram1_leftRows.map Grid.ofRows
private theorem box17629_6_gram1_left_eq : splitChild? row17629Orientation.signs box17629_6_gram1_run0 0 0 4 7 (-160771255761026) false = box17629_6_gram1_left := by decide +kernel

private def box17629_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram1_run0 0 0 4 7 (-160771255761026) true).map Grid.toRows)
private def box17629_6_gram1_right : Option (Grid 12) := box17629_6_gram1_rightRows.map Grid.ofRows
private theorem box17629_6_gram1_right_eq : splitChild? row17629Orientation.signs box17629_6_gram1_run0 0 0 4 7 (-160771255761026) true = box17629_6_gram1_right := by decide +kernel

private def box17629_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram1_left.bind (run row17629Orientation.signs 32 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096a6b5987586b482b497a4ba748693b34263426042843240314321976094a770969875b76582b497a476b2764286b194a797a5a8758475b7a47452974275427042))).map Grid.toRows)
private def box17629_6_gram2_run0 : Option (Grid 12) := box17629_6_gram2_run0Rows.map Grid.ofRows
private theorem box17629_6_gram2_run0_eq : (box17629_6_gram1_left.bind (run row17629Orientation.signs 32 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096a6b5987586b482b497a4ba748693b34263426042843240314321976094a770969875b76582b497a476b2764286b194a797a5a8758475b7a47452974275427042)) = box17629_6_gram2_run0 := by decide +kernel

private def box17629_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram2_run0.bind (run row17629Orientation.signs 26 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096))).map Grid.toRows)
private def box17629_6_gram2_run32 : Option (Grid 12) := box17629_6_gram2_run32Rows.map Grid.ofRows
private theorem box17629_6_gram2_run32_eq : (box17629_6_gram2_run0.bind (run row17629Orientation.signs 26 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096)) = box17629_6_gram2_run32 := by decide +kernel

private theorem box17629_6_gram2_run : box17629_6_gram1_left.bind (run row17629Orientation.signs 58 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096a6b5987586b482b497a4ba748693b34263426042843240314321976094a770969875b76582b497a476b2764286b194a797a5a8758475b7a47452974275427042) = box17629_6_gram2_run32 :=
  run_from_eq row17629Orientation.signs 32 26 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096a6b5987586b482b497a4ba748693b34263426042843240314321976094a770969875b76582b497a476b2764286b194a797a5a8758475b7a47452974275427042 box17629_6_gram2_run0_eq (box17629_6_gram2_run32_eq)

def box17629_6_gram2 : Tree 12 := .close 58 0x64323240432063984096987586b485b497a43294956492648693908398639243807263429460324074a963a9a3b894a784b67096a6b5987586b482b497a4ba748693b34263426042843240314321976094a770969875b76582b497a476b2764286b194a797a5a8758475b7a47452974275427042
private theorem box17629_6_gram2_checked : box17629_6_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_6_gram2_run (by decide +kernel)

private def box17629_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram1_right.bind (run row17629Orientation.signs 11 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b154))).map Grid.toRows)
private def box17629_6_gram3_run0 : Option (Grid 12) := box17629_6_gram3_run0Rows.map Grid.ofRows
private theorem box17629_6_gram3_run0_eq : (box17629_6_gram1_right.bind (run row17629Orientation.signs 11 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b154)) = box17629_6_gram3_run0 := by decide +kernel

private theorem box17629_6_gram3_run : box17629_6_gram1_right.bind (run row17629Orientation.signs 11 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b154) = box17629_6_gram3_run0 :=
  box17629_6_gram3_run0_eq

private def box17629_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram3_run0 0 0 4 7 (-144387319492558) false).map Grid.toRows)
private def box17629_6_gram3_left : Option (Grid 12) := box17629_6_gram3_leftRows.map Grid.ofRows
private theorem box17629_6_gram3_left_eq : splitChild? row17629Orientation.signs box17629_6_gram3_run0 0 0 4 7 (-144387319492558) false = box17629_6_gram3_left := by decide +kernel

private def box17629_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_6_gram3_run0 0 0 4 7 (-144387319492558) true).map Grid.toRows)
private def box17629_6_gram3_right : Option (Grid 12) := box17629_6_gram3_rightRows.map Grid.ofRows
private theorem box17629_6_gram3_right_eq : splitChild? row17629Orientation.signs box17629_6_gram3_run0 0 0 4 7 (-144387319492558) true = box17629_6_gram3_right := by decide +kernel

private def box17629_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram3_left.bind (run row17629Orientation.signs 32 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096a6b5a2b5ba74b0426042a0b1b7814031432121b7b795709597a471a4ba74a17471b2a0b2a0729462b78192b6a2b5b9a57095a1b4b7a497a471a4ba7475427142))).map Grid.toRows)
private def box17629_6_gram4_run0 : Option (Grid 12) := box17629_6_gram4_run0Rows.map Grid.ofRows
private theorem box17629_6_gram4_run0_eq : (box17629_6_gram3_left.bind (run row17629Orientation.signs 32 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096a6b5a2b5ba74b0426042a0b1b7814031432121b7b795709597a471a4ba74a17471b2a0b2a0729462b78192b6a2b5b9a57095a1b4b7a497a471a4ba7475427142)) = box17629_6_gram4_run0 := by decide +kernel

private def box17629_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram4_run0.bind (run row17629Orientation.signs 12 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096))).map Grid.toRows)
private def box17629_6_gram4_run32 : Option (Grid 12) := box17629_6_gram4_run32Rows.map Grid.ofRows
private theorem box17629_6_gram4_run32_eq : (box17629_6_gram4_run0.bind (run row17629Orientation.signs 12 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096)) = box17629_6_gram4_run32 := by decide +kernel

private theorem box17629_6_gram4_run : box17629_6_gram3_left.bind (run row17629Orientation.signs 44 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096a6b5a2b5ba74b0426042a0b1b7814031432121b7b795709597a471a4ba74a17471b2a0b2a0729462b78192b6a2b5b9a57095a1b4b7a497a471a4ba7475427142) = box17629_6_gram4_run32 :=
  run_from_eq row17629Orientation.signs 32 12 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096a6b5a2b5ba74b0426042a0b1b7814031432121b7b795709597a471a4ba74a17471b2a0b2a0729462b78192b6a2b5b9a57095a1b4b7a497a471a4ba7475427142 box17629_6_gram4_run0_eq (box17629_6_gram4_run32_eq)

def box17629_6_gram4 : Tree 12 := .close 44 0x63a9a6b5ba42a34263424321a2b03240a2b721b7a0b7a096a6b5a2b5ba74b0426042a0b1b7814031432121b7b795709597a471a4ba74a17471b2a0b2a0729462b78192b6a2b5b9a57095a1b4b7a497a471a4ba7475427142
private theorem box17629_6_gram4_checked : box17629_6_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box17629_6_gram4_run (by decide +kernel)

private def box17629_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742))).map Grid.toRows)
private def box17629_6_gram5_run0 : Option (Grid 12) := box17629_6_gram5_run0Rows.map Grid.ofRows
private theorem box17629_6_gram5_run0_eq : (box17629_6_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742)) = box17629_6_gram5_run0 := by decide +kernel

private theorem box17629_6_gram5_run : box17629_6_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742) = box17629_6_gram5_run0 :=
  box17629_6_gram5_run0_eq

def box17629_6_gram5 : Tree 12 := .close 2 0xb472b742
private theorem box17629_6_gram5_checked : box17629_6_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box17629_6_gram5_run (by decide +kernel)

def box17629_6_gram3 : Tree 12 := .split 11 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b154 4 7 (-144387319492558) box17629_6_gram4 box17629_6_gram5
private theorem box17629_6_gram3_checked : box17629_6_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_6_gram3_run box17629_6_gram3_left_eq box17629_6_gram3_right_eq box17629_6_gram4_checked box17629_6_gram5_checked

def box17629_6_gram1 : Tree 12 := .split 23 0x516461428432213092b694603240604240314321b96021303240b04260424031432121303240b765403143212130 4 7 (-160771255761026) box17629_6_gram2 box17629_6_gram3
private theorem box17629_6_gram1_checked : box17629_6_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_6_gram1_run box17629_6_gram1_left_eq box17629_6_gram1_right_eq box17629_6_gram2_checked box17629_6_gram3_checked

private def box17629_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_6_gram0_right.bind (run row17629Orientation.signs 9 0x73b8b76576427542b3427342432132402130))).map Grid.toRows)
private def box17629_6_gram6_run0 : Option (Grid 12) := box17629_6_gram6_run0Rows.map Grid.ofRows
private theorem box17629_6_gram6_run0_eq : (box17629_6_gram0_right.bind (run row17629Orientation.signs 9 0x73b8b76576427542b3427342432132402130)) = box17629_6_gram6_run0 := by decide +kernel

private theorem box17629_6_gram6_run : box17629_6_gram0_right.bind (run row17629Orientation.signs 9 0x73b8b76576427542b3427342432132402130) = box17629_6_gram6_run0 :=
  box17629_6_gram6_run0_eq

def box17629_6_gram6 : Tree 12 := .close 9 0x73b8b76576427542b3427342432132402130
private theorem box17629_6_gram6_checked : box17629_6_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_6_gram6_run (by decide +kernel)

def box17629_6_gram0 : Tree 12 := .split 19 0x40314321324040314321213032404321432032104265216440627452514242b661b476b2b062 4 7 (-128003383224089) box17629_6_gram1 box17629_6_gram6
private theorem box17629_6_gram0_checked : box17629_6_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_6_start = true :=
  Tree.checkToFrom_split_eq box17629_6_gram0_run box17629_6_gram0_left_eq box17629_6_gram0_right_eq box17629_6_gram1_checked box17629_6_gram6_checked

def box17629_6 : CoherenceTree 12 := .box box17629_6_gram0

theorem box17629_6_checked : box17629_6.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17629_6_gram0)
    box17629_6_start_eq box17629_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
