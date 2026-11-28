module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram807_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_27_gram808_run0 : Option (Grid 12) := box12112_27_gram808_run0Rows.map Grid.ofRows
private theorem box12112_27_gram808_run0_eq : (box12112_27_gram807_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_27_gram808_run0 := by decide +kernel

private theorem box12112_27_gram808_run : box12112_27_gram807_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_27_gram808_run0 :=
  box12112_27_gram808_run0_eq

private def box12112_27_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_run0 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram808_left : Option (Grid 12) := box12112_27_gram808_leftRows.map Grid.ofRows
private theorem box12112_27_gram808_left_eq : splitChild? row12112Orientation.signs box12112_27_gram808_run0 0 0 3 6 (91191764884487) false = box12112_27_gram808_left := by decide +kernel

private def box12112_27_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_run0 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram808_right : Option (Grid 12) := box12112_27_gram808_rightRows.map Grid.ofRows
private theorem box12112_27_gram808_right_eq : splitChild? row12112Orientation.signs box12112_27_gram808_run0 0 0 3 6 (91191764884487) true = box12112_27_gram808_right := by decide +kernel

private theorem box12112_27_gram809_run : box12112_27_gram808_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram808_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram808_left

private def box12112_27_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_left 0 0 2 8 (-186368748198402) false).map Grid.toRows)
private def box12112_27_gram809_left : Option (Grid 12) := box12112_27_gram809_leftRows.map Grid.ofRows
private theorem box12112_27_gram809_left_eq : splitChild? row12112Orientation.signs box12112_27_gram808_left 0 0 2 8 (-186368748198402) false = box12112_27_gram809_left := by decide +kernel

private def box12112_27_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_left 0 0 2 8 (-186368748198402) true).map Grid.toRows)
private def box12112_27_gram809_right : Option (Grid 12) := box12112_27_gram809_rightRows.map Grid.ofRows
private theorem box12112_27_gram809_right_eq : splitChild? row12112Orientation.signs box12112_27_gram808_left 0 0 2 8 (-186368748198402) true = box12112_27_gram809_right := by decide +kernel

private def box12112_27_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram809_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram810_run0 : Option (Grid 12) := box12112_27_gram810_run0Rows.map Grid.ofRows
private theorem box12112_27_gram810_run0_eq : (box12112_27_gram809_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram810_run0 := by decide +kernel

private theorem box12112_27_gram810_run : box12112_27_gram809_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram810_run0 :=
  box12112_27_gram810_run0_eq

def box12112_27_gram810 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram810_checked : box12112_27_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram809_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram810_run (by decide +kernel)

private def box12112_27_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram809_right.bind (run row12112Orientation.signs 32 0x756376b265323280728572837563b263b3727632653280323280b38772857283b8737563b37276328032328080323280b3877283b832653280323280508280323280))).map Grid.toRows)
private def box12112_27_gram811_run0 : Option (Grid 12) := box12112_27_gram811_run0Rows.map Grid.ofRows
private theorem box12112_27_gram811_run0_eq : (box12112_27_gram809_right.bind (run row12112Orientation.signs 32 0x756376b265323280728572837563b263b3727632653280323280b38772857283b8737563b37276328032328080323280b3877283b832653280323280508280323280)) = box12112_27_gram811_run0 := by decide +kernel

private def box12112_27_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram811_run0.bind (run row12112Orientation.signs 1 0x7563))).map Grid.toRows)
private def box12112_27_gram811_run32 : Option (Grid 12) := box12112_27_gram811_run32Rows.map Grid.ofRows
private theorem box12112_27_gram811_run32_eq : (box12112_27_gram811_run0.bind (run row12112Orientation.signs 1 0x7563)) = box12112_27_gram811_run32 := by decide +kernel

private theorem box12112_27_gram811_run : box12112_27_gram809_right.bind (run row12112Orientation.signs 33 0x756376b265323280728572837563b263b3727632653280323280b38772857283b8737563b37276328032328080323280b3877283b832653280323280508280323280) = box12112_27_gram811_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x756376b265323280728572837563b263b3727632653280323280b38772857283b8737563b37276328032328080323280b3877283b832653280323280508280323280 box12112_27_gram811_run0_eq (box12112_27_gram811_run32_eq)

private def box12112_27_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram811_run32 0 0 2 3 (44229678024427) false).map Grid.toRows)
private def box12112_27_gram811_left : Option (Grid 12) := box12112_27_gram811_leftRows.map Grid.ofRows
private theorem box12112_27_gram811_left_eq : splitChild? row12112Orientation.signs box12112_27_gram811_run32 0 0 2 3 (44229678024427) false = box12112_27_gram811_left := by decide +kernel

private def box12112_27_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram811_run32 0 0 2 3 (44229678024427) true).map Grid.toRows)
private def box12112_27_gram811_right : Option (Grid 12) := box12112_27_gram811_rightRows.map Grid.ofRows
private theorem box12112_27_gram811_right_eq : splitChild? row12112Orientation.signs box12112_27_gram811_run32 0 0 2 3 (44229678024427) true = box12112_27_gram811_right := by decide +kernel

private def box12112_27_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram811_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b3627285b263b37275327285b263b37275327285b26375325132b38772857283b873b1735163a7b2b362516261322130))).map Grid.toRows)
private def box12112_27_gram812_run0 : Option (Grid 12) := box12112_27_gram812_run0Rows.map Grid.ofRows
private theorem box12112_27_gram812_run0_eq : (box12112_27_gram811_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b3627285b263b37275327285b263b37275327285b26375325132b38772857283b873b1735163a7b2b362516261322130)) = box12112_27_gram812_run0 := by decide +kernel

private theorem box12112_27_gram812_run : box12112_27_gram811_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b3627285b263b37275327285b263b37275327285b26375325132b38772857283b873b1735163a7b2b362516261322130) = box12112_27_gram812_run0 :=
  box12112_27_gram812_run0_eq

private def box12112_27_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram812_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram812_left : Option (Grid 12) := box12112_27_gram812_leftRows.map Grid.ofRows
private theorem box12112_27_gram812_left_eq : splitChild? row12112Orientation.signs box12112_27_gram812_run0 0 0 3 6 (79414942789378) false = box12112_27_gram812_left := by decide +kernel

private def box12112_27_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram812_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram812_right : Option (Grid 12) := box12112_27_gram812_rightRows.map Grid.ofRows
private theorem box12112_27_gram812_right_eq : splitChild? row12112Orientation.signs box12112_27_gram812_run0 0 0 3 6 (79414942789378) true = box12112_27_gram812_right := by decide +kernel

private theorem box12112_27_gram813_run : box12112_27_gram812_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram812_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram812_left

private def box12112_27_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram812_left 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram813_left : Option (Grid 12) := box12112_27_gram813_leftRows.map Grid.ofRows
private theorem box12112_27_gram813_left_eq : splitChild? row12112Orientation.signs box12112_27_gram812_left 0 0 2 8 (-175073129379817) false = box12112_27_gram813_left := by decide +kernel

private def box12112_27_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram812_left 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram813_right : Option (Grid 12) := box12112_27_gram813_rightRows.map Grid.ofRows
private theorem box12112_27_gram813_right_eq : splitChild? row12112Orientation.signs box12112_27_gram812_left 0 0 2 8 (-175073129379817) true = box12112_27_gram813_right := by decide +kernel

private def box12112_27_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram813_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram814_run0 : Option (Grid 12) := box12112_27_gram814_run0Rows.map Grid.ofRows
private theorem box12112_27_gram814_run0_eq : (box12112_27_gram813_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram814_run0 := by decide +kernel

private theorem box12112_27_gram814_run : box12112_27_gram813_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram814_run0 :=
  box12112_27_gram814_run0_eq

def box12112_27_gram814 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram814_checked : box12112_27_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram813_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram814_run (by decide +kernel)

private def box12112_27_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram813_right.bind (run row12112Orientation.signs 29 0xb372a3b5a285b263b372b362a3b8a2b8a8b57285b873b5637563b26376b2b372b362b263b372b362a3b772857563b26376b2b372653272855382))).map Grid.toRows)
private def box12112_27_gram815_run0 : Option (Grid 12) := box12112_27_gram815_run0Rows.map Grid.ofRows
private theorem box12112_27_gram815_run0_eq : (box12112_27_gram813_right.bind (run row12112Orientation.signs 29 0xb372a3b5a285b263b372b362a3b8a2b8a8b57285b873b5637563b26376b2b372b362b263b372b362a3b772857563b26376b2b372653272855382)) = box12112_27_gram815_run0 := by decide +kernel

private theorem box12112_27_gram815_run : box12112_27_gram813_right.bind (run row12112Orientation.signs 29 0xb372a3b5a285b263b372b362a3b8a2b8a8b57285b873b5637563b26376b2b372b362b263b372b362a3b772857563b26376b2b372653272855382) = box12112_27_gram815_run0 :=
  box12112_27_gram815_run0_eq

private def box12112_27_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram815_run0 0 0 2 3 (36229881381315) false).map Grid.toRows)
private def box12112_27_gram815_left : Option (Grid 12) := box12112_27_gram815_leftRows.map Grid.ofRows
private theorem box12112_27_gram815_left_eq : splitChild? row12112Orientation.signs box12112_27_gram815_run0 0 0 2 3 (36229881381315) false = box12112_27_gram815_left := by decide +kernel

private def box12112_27_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram815_run0 0 0 2 3 (36229881381315) true).map Grid.toRows)
private def box12112_27_gram815_right : Option (Grid 12) := box12112_27_gram815_rightRows.map Grid.ofRows
private theorem box12112_27_gram815_right_eq : splitChild? row12112Orientation.signs box12112_27_gram815_run0 0 0 2 3 (36229881381315) true = box12112_27_gram815_right := by decide +kernel

private def box12112_27_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram815_left.bind (run row12112Orientation.signs 13 0x325151bab583b873b5635382b372b3626532b132a13251322130))).map Grid.toRows)
private def box12112_27_gram816_run0 : Option (Grid 12) := box12112_27_gram816_run0Rows.map Grid.ofRows
private theorem box12112_27_gram816_run0_eq : (box12112_27_gram815_left.bind (run row12112Orientation.signs 13 0x325151bab583b873b5635382b372b3626532b132a13251322130)) = box12112_27_gram816_run0 := by decide +kernel

private theorem box12112_27_gram816_run : box12112_27_gram815_left.bind (run row12112Orientation.signs 13 0x325151bab583b873b5635382b372b3626532b132a13251322130) = box12112_27_gram816_run0 :=
  box12112_27_gram816_run0_eq

def box12112_27_gram816 : Tree 12 := .close 13 0x325151bab583b873b5635382b372b3626532b132a13251322130
private theorem box12112_27_gram816_checked : box12112_27_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram815_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram816_run (by decide +kernel)

private def box12112_27_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram815_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram817_run0 : Option (Grid 12) := box12112_27_gram817_run0Rows.map Grid.ofRows
private theorem box12112_27_gram817_run0_eq : (box12112_27_gram815_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram817_run0 := by decide +kernel

private theorem box12112_27_gram817_run : box12112_27_gram815_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram817_run0 :=
  box12112_27_gram817_run0_eq

def box12112_27_gram817 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram817_checked : box12112_27_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram815_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram817_run (by decide +kernel)

def box12112_27_gram815 : Tree 12 := .split 29 0xb372a3b5a285b263b372b362a3b8a2b8a8b57285b873b5637563b26376b2b372b362b263b372b362a3b772857563b26376b2b372653272855382 2 3 (36229881381315) box12112_27_gram816 box12112_27_gram817
private theorem box12112_27_gram815_checked : box12112_27_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram813_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram815_run box12112_27_gram815_left_eq box12112_27_gram815_right_eq box12112_27_gram816_checked box12112_27_gram817_checked

def box12112_27_gram813 : Tree 12 := .split 0 0x0 2 8 (-175073129379817) box12112_27_gram814 box12112_27_gram815
private theorem box12112_27_gram813_checked : box12112_27_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram812_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram813_run box12112_27_gram813_left_eq box12112_27_gram813_right_eq box12112_27_gram814_checked box12112_27_gram815_checked

private def box12112_27_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram812_right.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b57285b873b5637563b26376b2b372b362653253b8a3b77285b873b5637563b26376b2b372b36265325386728586737563b26376b2b372b3628632763265326132))).map Grid.toRows)
private def box12112_27_gram818_run0 : Option (Grid 12) := box12112_27_gram818_run0Rows.map Grid.ofRows
private theorem box12112_27_gram818_run0_eq : (box12112_27_gram812_right.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b57285b873b5637563b26376b2b372b362653253b8a3b77285b873b5637563b26376b2b372b36265325386728586737563b26376b2b372b3628632763265326132)) = box12112_27_gram818_run0 := by decide +kernel

private def box12112_27_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run0.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b5))).map Grid.toRows)
private def box12112_27_gram818_run32 : Option (Grid 12) := box12112_27_gram818_run32Rows.map Grid.ofRows
private theorem box12112_27_gram818_run32_eq : (box12112_27_gram818_run0.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b5)) = box12112_27_gram818_run32 := by decide +kernel

private def box12112_27_gram818_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run32.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b36276326532))).map Grid.toRows)
private def box12112_27_gram818_run64 : Option (Grid 12) := box12112_27_gram818_run64Rows.map Grid.ofRows
private theorem box12112_27_gram818_run64_eq : (box12112_27_gram818_run32.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b36276326532)) = box12112_27_gram818_run64 := by decide +kernel

private def box12112_27_gram818_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run64.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8))).map Grid.toRows)
private def box12112_27_gram818_run96 : Option (Grid 12) := box12112_27_gram818_run96Rows.map Grid.ofRows
private theorem box12112_27_gram818_run96_eq : (box12112_27_gram818_run64.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8)) = box12112_27_gram818_run96 := by decide +kernel

private def box12112_27_gram818_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run96.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a253))).map Grid.toRows)
private def box12112_27_gram818_run128 : Option (Grid 12) := box12112_27_gram818_run128Rows.map Grid.ofRows
private theorem box12112_27_gram818_run128_eq : (box12112_27_gram818_run96.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a253)) = box12112_27_gram818_run128 := by decide +kernel

private def box12112_27_gram818_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run128.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285))).map Grid.toRows)
private def box12112_27_gram818_run160 : Option (Grid 12) := box12112_27_gram818_run160Rows.map Grid.ofRows
private theorem box12112_27_gram818_run160_eq : (box12112_27_gram818_run128.bind (run row12112Orientation.signs 32 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285)) = box12112_27_gram818_run160 := by decide +kernel

private def box12112_27_gram818_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_run160.bind (run row12112Orientation.signs 25 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a3214310))).map Grid.toRows)
private def box12112_27_gram818_run192 : Option (Grid 12) := box12112_27_gram818_run192Rows.map Grid.ofRows
private theorem box12112_27_gram818_run192_eq : (box12112_27_gram818_run160.bind (run row12112Orientation.signs 25 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a3214310)) = box12112_27_gram818_run192 := by decide +kernel

private theorem box12112_27_gram818_run : box12112_27_gram812_right.bind (run row12112Orientation.signs 217 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b57285b873b5637563b26376b2b372b362653253b8a3b77285b873b5637563b26376b2b372b36265325386728586737563b26376b2b372b3628632763265326132) = box12112_27_gram818_run192 :=
  run_from_eq row12112Orientation.signs 32 185 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b57285b873b5637563b26376b2b372b362653253b8a3b77285b873b5637563b26376b2b372b36265325386728586737563b26376b2b372b3628632763265326132 box12112_27_gram818_run0_eq (run_from_eq row12112Orientation.signs 32 153 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b5 box12112_27_gram818_run32_eq (run_from_eq row12112Orientation.signs 32 121 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b36276326532 box12112_27_gram818_run64_eq (run_from_eq row12112Orientation.signs 32 89 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8 box12112_27_gram818_run96_eq (run_from_eq row12112Orientation.signs 32 57 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a253 box12112_27_gram818_run128_eq (run_from_eq row12112Orientation.signs 32 25 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285 box12112_27_gram818_run160_eq (box12112_27_gram818_run192_eq))))))

private def box12112_27_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram818_run192 0 0 2 8 (-175073129379817) false).map Grid.toRows)
private def box12112_27_gram818_left : Option (Grid 12) := box12112_27_gram818_leftRows.map Grid.ofRows
private theorem box12112_27_gram818_left_eq : splitChild? row12112Orientation.signs box12112_27_gram818_run192 0 0 2 8 (-175073129379817) false = box12112_27_gram818_left := by decide +kernel

private def box12112_27_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram818_run192 0 0 2 8 (-175073129379817) true).map Grid.toRows)
private def box12112_27_gram818_right : Option (Grid 12) := box12112_27_gram818_rightRows.map Grid.ofRows
private theorem box12112_27_gram818_right_eq : splitChild? row12112Orientation.signs box12112_27_gram818_run192 0 0 2 8 (-175073129379817) true = box12112_27_gram818_right := by decide +kernel

private def box12112_27_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram819_run0 : Option (Grid 12) := box12112_27_gram819_run0Rows.map Grid.ofRows
private theorem box12112_27_gram819_run0_eq : (box12112_27_gram818_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram819_run0 := by decide +kernel

private theorem box12112_27_gram819_run : box12112_27_gram818_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram819_run0 :=
  box12112_27_gram819_run0_eq

def box12112_27_gram819 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram819_checked : box12112_27_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram819_run (by decide +kernel)

private def box12112_27_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram818_right.bind (run row12112Orientation.signs 24 0xb243b372435154ba51bab49642a57285a154a2b3b5637563b263a3b2b982b372b3626532b132513264514251a3215310))).map Grid.toRows)
private def box12112_27_gram820_run0 : Option (Grid 12) := box12112_27_gram820_run0Rows.map Grid.ofRows
private theorem box12112_27_gram820_run0_eq : (box12112_27_gram818_right.bind (run row12112Orientation.signs 24 0xb243b372435154ba51bab49642a57285a154a2b3b5637563b263a3b2b982b372b3626532b132513264514251a3215310)) = box12112_27_gram820_run0 := by decide +kernel

private theorem box12112_27_gram820_run : box12112_27_gram818_right.bind (run row12112Orientation.signs 24 0xb243b372435154ba51bab49642a57285a154a2b3b5637563b263a3b2b982b372b3626532b132513264514251a3215310) = box12112_27_gram820_run0 :=
  box12112_27_gram820_run0_eq

def box12112_27_gram820 : Tree 12 := .close 24 0xb243b372435154ba51bab49642a57285a154a2b3b5637563b263a3b2b982b372b3626532b132513264514251a3215310
private theorem box12112_27_gram820_checked : box12112_27_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram818_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram820_run (by decide +kernel)

def box12112_27_gram818 : Tree 12 := .split 217 0x54ba51baa2b87285a865a16576b3b873b5637563b263a25361532153b372b3626532b432b1326132513242515031a321431051baa6b853b8928642a57285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132513254a14051a32154ba51baa6b853b8a2b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b13261325132a32151baa6b853b87285a865a16576b3b8738673b5637563b263a25361532153b372b36276326532b132a32151baa6b853b87285a86576b372b3b583b8738673b5637563b2635163a253b372b36276326532b132a132a321a6b853b8a2b8a2857285a865a365a16576b372b3b8738673b5637563b263b372b36276326532a132a6b853b8728576b3b8738673b5637563b2635163b372b3627632653253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b26376b2b372b3626532a3b853b8a8b57285b873b5637563b26376b2b372b362653253b8a3b77285b873b5637563b26376b2b372b36265325386728586737563b26376b2b372b3628632763265326132 2 8 (-175073129379817) box12112_27_gram819 box12112_27_gram820
private theorem box12112_27_gram818_checked : box12112_27_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram812_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram818_run box12112_27_gram818_left_eq box12112_27_gram818_right_eq box12112_27_gram819_checked box12112_27_gram820_checked

def box12112_27_gram812 : Tree 12 := .split 32 0xb263b372b362b263b372b362b263b372b3627285b263b37275327285b263b37275327285b26375325132b38772857283b873b1735163a7b2b362516261322130 3 6 (79414942789378) box12112_27_gram813 box12112_27_gram818
private theorem box12112_27_gram812_checked : box12112_27_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram811_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram812_run box12112_27_gram812_left_eq box12112_27_gram812_right_eq box12112_27_gram813_checked box12112_27_gram818_checked

private def box12112_27_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram811_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram821_run0 : Option (Grid 12) := box12112_27_gram821_run0Rows.map Grid.ofRows
private theorem box12112_27_gram821_run0_eq : (box12112_27_gram811_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram821_run0 := by decide +kernel

private theorem box12112_27_gram821_run : box12112_27_gram811_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram821_run0 :=
  box12112_27_gram821_run0_eq

def box12112_27_gram821 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram821_checked : box12112_27_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram821_run (by decide +kernel)

def box12112_27_gram811 : Tree 12 := .split 33 0x756376b265323280728572837563b263b3727632653280323280b38772857283b8737563b37276328032328080323280b3877283b832653280323280508280323280 2 3 (44229678024427) box12112_27_gram812 box12112_27_gram821
private theorem box12112_27_gram811_checked : box12112_27_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram809_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram811_run box12112_27_gram811_left_eq box12112_27_gram811_right_eq box12112_27_gram812_checked box12112_27_gram821_checked

def box12112_27_gram809 : Tree 12 := .split 0 0x0 2 8 (-186368748198402) box12112_27_gram810 box12112_27_gram811
private theorem box12112_27_gram809_checked : box12112_27_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram808_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram809_run box12112_27_gram809_left_eq box12112_27_gram809_right_eq box12112_27_gram810_checked box12112_27_gram811_checked

private theorem box12112_27_gram822_run : box12112_27_gram808_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram808_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram808_right

private def box12112_27_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_right 0 0 2 8 (-186368748198402) false).map Grid.toRows)
private def box12112_27_gram822_left : Option (Grid 12) := box12112_27_gram822_leftRows.map Grid.ofRows
private theorem box12112_27_gram822_left_eq : splitChild? row12112Orientation.signs box12112_27_gram808_right 0 0 2 8 (-186368748198402) false = box12112_27_gram822_left := by decide +kernel

private def box12112_27_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram808_right 0 0 2 8 (-186368748198402) true).map Grid.toRows)
private def box12112_27_gram822_right : Option (Grid 12) := box12112_27_gram822_rightRows.map Grid.ofRows
private theorem box12112_27_gram822_right_eq : splitChild? row12112Orientation.signs box12112_27_gram808_right 0 0 2 8 (-186368748198402) true = box12112_27_gram822_right := by decide +kernel

private def box12112_27_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram822_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_27_gram823_run0 : Option (Grid 12) := box12112_27_gram823_run0Rows.map Grid.ofRows
private theorem box12112_27_gram823_run0_eq : (box12112_27_gram822_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_27_gram823_run0 := by decide +kernel

private theorem box12112_27_gram823_run : box12112_27_gram822_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_27_gram823_run0 :=
  box12112_27_gram823_run0_eq

def box12112_27_gram823 : Tree 12 := .close 1 0x8120
private theorem box12112_27_gram823_checked : box12112_27_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram822_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram823_run (by decide +kernel)

private def box12112_27_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram822_right.bind (run row12112Orientation.signs 28 0xb38772857283b8737563b26376b2b36265323280b387b873b263b362b387b873b263b36280323280b3877283b873b263b36280323280b263))).map Grid.toRows)
private def box12112_27_gram824_run0 : Option (Grid 12) := box12112_27_gram824_run0Rows.map Grid.ofRows
private theorem box12112_27_gram824_run0_eq : (box12112_27_gram822_right.bind (run row12112Orientation.signs 28 0xb38772857283b8737563b26376b2b36265323280b387b873b263b362b387b873b263b36280323280b3877283b873b263b36280323280b263)) = box12112_27_gram824_run0 := by decide +kernel

private theorem box12112_27_gram824_run : box12112_27_gram822_right.bind (run row12112Orientation.signs 28 0xb38772857283b8737563b26376b2b36265323280b387b873b263b362b387b873b263b36280323280b3877283b873b263b36280323280b263) = box12112_27_gram824_run0 :=
  box12112_27_gram824_run0_eq

private def box12112_27_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram824_run0 0 0 2 3 (44229678024427) false).map Grid.toRows)
private def box12112_27_gram824_left : Option (Grid 12) := box12112_27_gram824_leftRows.map Grid.ofRows
private theorem box12112_27_gram824_left_eq : splitChild? row12112Orientation.signs box12112_27_gram824_run0 0 0 2 3 (44229678024427) false = box12112_27_gram824_left := by decide +kernel

private def box12112_27_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram824_run0 0 0 2 3 (44229678024427) true).map Grid.toRows)
private def box12112_27_gram824_right : Option (Grid 12) := box12112_27_gram824_rightRows.map Grid.ofRows
private theorem box12112_27_gram824_right_eq : splitChild? row12112Orientation.signs box12112_27_gram824_run0 0 0 2 3 (44229678024427) true = box12112_27_gram824_right := by decide +kernel

private def box12112_27_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram824_left.bind (run row12112Orientation.signs 32 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8b3877285b8737563b26376b2b372b362b53253b8b3877285b873b563b263b3627532b38772857283b873b263b36275326532))).map Grid.toRows)
private def box12112_27_gram825_run0 : Option (Grid 12) := box12112_27_gram825_run0Rows.map Grid.ofRows
private theorem box12112_27_gram825_run0_eq : (box12112_27_gram824_left.bind (run row12112Orientation.signs 32 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8b3877285b8737563b26376b2b372b362b53253b8b3877285b873b563b263b3627532b38772857283b873b263b36275326532)) = box12112_27_gram825_run0 := by decide +kernel

private def box12112_27_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram825_run0.bind (run row12112Orientation.signs 32 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563))).map Grid.toRows)
private def box12112_27_gram825_run32 : Option (Grid 12) := box12112_27_gram825_run32Rows.map Grid.ofRows
private theorem box12112_27_gram825_run32_eq : (box12112_27_gram825_run0.bind (run row12112Orientation.signs 32 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563)) = box12112_27_gram825_run32 := by decide +kernel

private def box12112_27_gram825_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram825_run32.bind (run row12112Orientation.signs 19 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b87285))).map Grid.toRows)
private def box12112_27_gram825_run64 : Option (Grid 12) := box12112_27_gram825_run64Rows.map Grid.ofRows
private theorem box12112_27_gram825_run64_eq : (box12112_27_gram825_run32.bind (run row12112Orientation.signs 19 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b87285)) = box12112_27_gram825_run64 := by decide +kernel

private theorem box12112_27_gram825_run : box12112_27_gram824_left.bind (run row12112Orientation.signs 83 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8b3877285b8737563b26376b2b372b362b53253b8b3877285b873b563b263b3627532b38772857283b873b263b36275326532) = box12112_27_gram825_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8b3877285b8737563b26376b2b372b362b53253b8b3877285b873b563b263b3627532b38772857283b873b263b36275326532 box12112_27_gram825_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563 box12112_27_gram825_run32_eq (box12112_27_gram825_run64_eq))

def box12112_27_gram825 : Tree 12 := .close 83 0x803232b6b37272857583b263b372b36253b832b672857583b873b263b372b362b53253b872857583b873b263b372b362b53253b87285b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8b3877285b8737563b26376b2b372b362b53253b8b3877285b873b563b263b3627532b38772857283b873b263b36275326532
private theorem box12112_27_gram825_checked : box12112_27_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram824_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram825_run (by decide +kernel)

private def box12112_27_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram824_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram826_run0 : Option (Grid 12) := box12112_27_gram826_run0Rows.map Grid.ofRows
private theorem box12112_27_gram826_run0_eq : (box12112_27_gram824_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram826_run0 := by decide +kernel

private theorem box12112_27_gram826_run : box12112_27_gram824_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram826_run0 :=
  box12112_27_gram826_run0_eq

def box12112_27_gram826 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram826_checked : box12112_27_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram824_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram826_run (by decide +kernel)

def box12112_27_gram824 : Tree 12 := .split 28 0xb38772857283b8737563b26376b2b36265323280b387b873b263b362b387b873b263b36280323280b3877283b873b263b36280323280b263 2 3 (44229678024427) box12112_27_gram825 box12112_27_gram826
private theorem box12112_27_gram824_checked : box12112_27_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram822_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram824_run box12112_27_gram824_left_eq box12112_27_gram824_right_eq box12112_27_gram825_checked box12112_27_gram826_checked

def box12112_27_gram822 : Tree 12 := .split 0 0x0 2 8 (-186368748198402) box12112_27_gram823 box12112_27_gram824
private theorem box12112_27_gram822_checked : box12112_27_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram808_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram822_run box12112_27_gram822_left_eq box12112_27_gram822_right_eq box12112_27_gram823_checked box12112_27_gram824_checked

def box12112_27_gram808 : Tree 12 := .split 2 0x65828652 3 6 (91191764884487) box12112_27_gram809 box12112_27_gram822
theorem box12112_27_gram808_checked : box12112_27_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram807_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram808_run box12112_27_gram808_left_eq box12112_27_gram808_right_eq box12112_27_gram809_checked box12112_27_gram822_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
