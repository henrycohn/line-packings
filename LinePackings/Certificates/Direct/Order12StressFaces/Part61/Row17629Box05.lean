module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17629_5_start : Option (Grid 12) := box17629_5_startRows.map Grid.ofRows
private theorem box17629_5_start_eq : (some (angleStart row17629Pattern row17629Cuts (206373934487043, 206743370393976))) = box17629_5_start := by decide +kernel

private def box17629_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032104265216440b27452514242b661b476b2b062))).map Grid.toRows)
private def box17629_5_gram0_run0 : Option (Grid 12) := box17629_5_gram0_run0Rows.map Grid.ofRows
private theorem box17629_5_gram0_run0_eq : (box17629_5_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032104265216440b27452514242b661b476b2b062)) = box17629_5_gram0_run0 := by decide +kernel

private theorem box17629_5_gram0_run : box17629_5_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032104265216440b27452514242b661b476b2b062) = box17629_5_gram0_run0 :=
  box17629_5_gram0_run0_eq

private def box17629_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram0_run0 0 0 4 7 (-129074751467065) false).map Grid.toRows)
private def box17629_5_gram0_left : Option (Grid 12) := box17629_5_gram0_leftRows.map Grid.ofRows
private theorem box17629_5_gram0_left_eq : splitChild? row17629Orientation.signs box17629_5_gram0_run0 0 0 4 7 (-129074751467065) false = box17629_5_gram0_left := by decide +kernel

private def box17629_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram0_run0 0 0 4 7 (-129074751467065) true).map Grid.toRows)
private def box17629_5_gram0_right : Option (Grid 12) := box17629_5_gram0_rightRows.map Grid.ofRows
private theorem box17629_5_gram0_right_eq : splitChild? row17629Orientation.signs box17629_5_gram0_run0 0 0 4 7 (-129074751467065) true = box17629_5_gram0_right := by decide +kernel

private def box17629_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram0_left.bind (run row17629Orientation.signs 29 0x51649243b34263426142843274329460324092b6a39540314321b9602130536463425342b042604232404031432121303240b765403143212130))).map Grid.toRows)
private def box17629_5_gram1_run0 : Option (Grid 12) := box17629_5_gram1_run0Rows.map Grid.ofRows
private theorem box17629_5_gram1_run0_eq : (box17629_5_gram0_left.bind (run row17629Orientation.signs 29 0x51649243b34263426142843274329460324092b6a39540314321b9602130536463425342b042604232404031432121303240b765403143212130)) = box17629_5_gram1_run0 := by decide +kernel

private theorem box17629_5_gram1_run : box17629_5_gram0_left.bind (run row17629Orientation.signs 29 0x51649243b34263426142843274329460324092b6a39540314321b9602130536463425342b042604232404031432121303240b765403143212130) = box17629_5_gram1_run0 :=
  box17629_5_gram1_run0_eq

private def box17629_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram1_run0 0 0 4 7 (-161869796774277) false).map Grid.toRows)
private def box17629_5_gram1_left : Option (Grid 12) := box17629_5_gram1_leftRows.map Grid.ofRows
private theorem box17629_5_gram1_left_eq : splitChild? row17629Orientation.signs box17629_5_gram1_run0 0 0 4 7 (-161869796774277) false = box17629_5_gram1_left := by decide +kernel

private def box17629_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram1_run0 0 0 4 7 (-161869796774277) true).map Grid.toRows)
private def box17629_5_gram1_right : Option (Grid 12) := box17629_5_gram1_rightRows.map Grid.ofRows
private theorem box17629_5_gram1_right_eq : splitChild? row17629Orientation.signs box17629_5_gram1_run0 0 0 4 7 (-161869796774277) true = box17629_5_gram1_right := by decide +kernel

private def box17629_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram1_left.bind (run row17629Orientation.signs 32 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031324074a963a943a9a3b894a784b67096a6b5987586b482b497a4ba748693974286b1924094a797a5a87598758475b765b7a497a4946274529742764275427042))).map Grid.toRows)
private def box17629_5_gram2_run0 : Option (Grid 12) := box17629_5_gram2_run0Rows.map Grid.ofRows
private theorem box17629_5_gram2_run0_eq : (box17629_5_gram1_left.bind (run row17629Orientation.signs 32 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031324074a963a943a9a3b894a784b67096a6b5987586b482b497a4ba748693974286b1924094a797a5a87598758475b765b7a497a4946274529742764275427042)) = box17629_5_gram2_run0 := by decide +kernel

private def box17629_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram2_run0.bind (run row17629Orientation.signs 18 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031))).map Grid.toRows)
private def box17629_5_gram2_run32 : Option (Grid 12) := box17629_5_gram2_run32Rows.map Grid.ofRows
private theorem box17629_5_gram2_run32_eq : (box17629_5_gram2_run0.bind (run row17629Orientation.signs 18 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031)) = box17629_5_gram2_run32 := by decide +kernel

private theorem box17629_5_gram2_run : box17629_5_gram1_left.bind (run row17629Orientation.signs 50 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031324074a963a943a9a3b894a784b67096a6b5987586b482b497a4ba748693974286b1924094a797a5a87598758475b765b7a497a4946274529742764275427042) = box17629_5_gram2_run32 :=
  run_from_eq row17629Orientation.signs 32 18 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031324074a963a943a9a3b894a784b67096a6b5987586b482b497a4ba748693974286b1924094a797a5a87598758475b765b7a497a4946274529742764275427042 box17629_5_gram2_run0_eq (box17629_5_gram2_run32_eq)

def box17629_5_gram2 : Tree 12 := .close 50 0x90769785768585b497a4609495648693908398638063406386b280727642634260424031324074a963a943a9a3b894a784b67096a6b5987586b482b497a4ba748693974286b1924094a797a5a87598758475b765b7a497a4946274529742764275427042
private theorem box17629_5_gram2_checked : box17629_5_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_5_gram2_run (by decide +kernel)

private def box17629_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram1_right.bind (run row17629Orientation.signs 26 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4b79597a4ba74b1549462))).map Grid.toRows)
private def box17629_5_gram3_run0 : Option (Grid 12) := box17629_5_gram3_run0Rows.map Grid.ofRows
private theorem box17629_5_gram3_run0_eq : (box17629_5_gram1_right.bind (run row17629Orientation.signs 26 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4b79597a4ba74b1549462)) = box17629_5_gram3_run0 := by decide +kernel

private theorem box17629_5_gram3_run : box17629_5_gram1_right.bind (run row17629Orientation.signs 26 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4b79597a4ba74b1549462) = box17629_5_gram3_run0 :=
  box17629_5_gram3_run0_eq

private def box17629_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram3_run0 0 0 4 7 (-145472274120671) false).map Grid.toRows)
private def box17629_5_gram3_left : Option (Grid 12) := box17629_5_gram3_leftRows.map Grid.ofRows
private theorem box17629_5_gram3_left_eq : splitChild? row17629Orientation.signs box17629_5_gram3_run0 0 0 4 7 (-145472274120671) false = box17629_5_gram3_left := by decide +kernel

private def box17629_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_5_gram3_run0 0 0 4 7 (-145472274120671) true).map Grid.toRows)
private def box17629_5_gram3_right : Option (Grid 12) := box17629_5_gram3_rightRows.map Grid.ofRows
private theorem box17629_5_gram3_right_eq : splitChild? row17629Orientation.signs box17629_5_gram3_run0 0 0 4 7 (-145472274120671) true = box17629_5_gram3_right := by decide +kernel

private def box17629_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram3_left.bind (run row17629Orientation.signs 28 0xba20a2b7b0a7b097a096a6b5a2b5b79597a4ba7470b29462a0b1b781a031a3b892b6b9a5b7957095a87597a471a4ba74a17471b275427142))).map Grid.toRows)
private def box17629_5_gram4_run0 : Option (Grid 12) := box17629_5_gram4_run0Rows.map Grid.ofRows
private theorem box17629_5_gram4_run0_eq : (box17629_5_gram3_left.bind (run row17629Orientation.signs 28 0xba20a2b7b0a7b097a096a6b5a2b5b79597a4ba7470b29462a0b1b781a031a3b892b6b9a5b7957095a87597a471a4ba74a17471b275427142)) = box17629_5_gram4_run0 := by decide +kernel

private theorem box17629_5_gram4_run : box17629_5_gram3_left.bind (run row17629Orientation.signs 28 0xba20a2b7b0a7b097a096a6b5a2b5b79597a4ba7470b29462a0b1b781a031a3b892b6b9a5b7957095a87597a471a4ba74a17471b275427142) = box17629_5_gram4_run0 :=
  box17629_5_gram4_run0_eq

def box17629_5_gram4 : Tree 12 := .close 28 0xba20a2b7b0a7b097a096a6b5a2b5b79597a4ba7470b29462a0b1b781a031a3b892b6b9a5b7957095a87597a471a4ba74a17471b275427142
private theorem box17629_5_gram4_checked : box17629_5_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box17629_5_gram4_run (by decide +kernel)

private def box17629_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742))).map Grid.toRows)
private def box17629_5_gram5_run0 : Option (Grid 12) := box17629_5_gram5_run0Rows.map Grid.ofRows
private theorem box17629_5_gram5_run0_eq : (box17629_5_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742)) = box17629_5_gram5_run0 := by decide +kernel

private theorem box17629_5_gram5_run : box17629_5_gram3_right.bind (run row17629Orientation.signs 2 0xb472b742) = box17629_5_gram5_run0 :=
  box17629_5_gram5_run0_eq

def box17629_5_gram5 : Tree 12 := .close 2 0xb472b742
private theorem box17629_5_gram5_checked : box17629_5_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box17629_5_gram5_run (by decide +kernel)

def box17629_5_gram3 : Tree 12 := .split 26 0xa1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4ba74b78171a4a1b4b79597a4ba74b1549462 4 7 (-145472274120671) box17629_5_gram4 box17629_5_gram5
private theorem box17629_5_gram3_checked : box17629_5_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_5_gram3_run box17629_5_gram3_left_eq box17629_5_gram3_right_eq box17629_5_gram4_checked box17629_5_gram5_checked

def box17629_5_gram1 : Tree 12 := .split 29 0x51649243b34263426142843274329460324092b6a39540314321b9602130536463425342b042604232404031432121303240b765403143212130 4 7 (-161869796774277) box17629_5_gram2 box17629_5_gram3
private theorem box17629_5_gram1_checked : box17629_5_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_5_gram1_run box17629_5_gram1_left_eq box17629_5_gram1_right_eq box17629_5_gram2_checked box17629_5_gram3_checked

private def box17629_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_5_gram0_right.bind (run row17629Orientation.signs 8 0x73b8b76576427542b342734243212130))).map Grid.toRows)
private def box17629_5_gram6_run0 : Option (Grid 12) := box17629_5_gram6_run0Rows.map Grid.ofRows
private theorem box17629_5_gram6_run0_eq : (box17629_5_gram0_right.bind (run row17629Orientation.signs 8 0x73b8b76576427542b342734243212130)) = box17629_5_gram6_run0 := by decide +kernel

private theorem box17629_5_gram6_run : box17629_5_gram0_right.bind (run row17629Orientation.signs 8 0x73b8b76576427542b342734243212130) = box17629_5_gram6_run0 :=
  box17629_5_gram6_run0_eq

def box17629_5_gram6 : Tree 12 := .close 8 0x73b8b76576427542b342734243212130
private theorem box17629_5_gram6_checked : box17629_5_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_5_gram6_run (by decide +kernel)

def box17629_5_gram0 : Tree 12 := .split 16 0x32404031432132404321432032104265216440b27452514242b661b476b2b062 4 7 (-129074751467065) box17629_5_gram1 box17629_5_gram6
private theorem box17629_5_gram0_checked : box17629_5_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_5_start = true :=
  Tree.checkToFrom_split_eq box17629_5_gram0_run box17629_5_gram0_left_eq box17629_5_gram0_right_eq box17629_5_gram1_checked box17629_5_gram6_checked

def box17629_5 : CoherenceTree 12 := .box box17629_5_gram0

theorem box17629_5_checked : box17629_5.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17629_5_gram0)
    box17629_5_start_eq box17629_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
