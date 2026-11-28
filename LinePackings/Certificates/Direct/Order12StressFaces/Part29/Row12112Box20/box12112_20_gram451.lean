module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram413_right.bind (run row12112Orientation.signs 3 0x512050636532))).map Grid.toRows)
private def box12112_20_gram451_run0 : Option (Grid 12) := box12112_20_gram451_run0Rows.map Grid.ofRows
private theorem box12112_20_gram451_run0_eq : (box12112_20_gram413_right.bind (run row12112Orientation.signs 3 0x512050636532)) = box12112_20_gram451_run0 := by decide +kernel

private theorem box12112_20_gram451_run : box12112_20_gram413_right.bind (run row12112Orientation.signs 3 0x512050636532) = box12112_20_gram451_run0 :=
  box12112_20_gram451_run0_eq

private def box12112_20_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram451_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram451_left : Option (Grid 12) := box12112_20_gram451_leftRows.map Grid.ofRows
private theorem box12112_20_gram451_left_eq : splitChild? row12112Orientation.signs box12112_20_gram451_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram451_left := by decide +kernel

private def box12112_20_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram451_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram451_right : Option (Grid 12) := box12112_20_gram451_rightRows.map Grid.ofRows
private theorem box12112_20_gram451_right_eq : splitChild? row12112Orientation.signs box12112_20_gram451_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram451_right := by decide +kernel

private theorem box12112_20_gram452_run : box12112_20_gram451_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram451_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram451_left

private def box12112_20_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram451_left 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram452_left : Option (Grid 12) := box12112_20_gram452_leftRows.map Grid.ofRows
private theorem box12112_20_gram452_left_eq : splitChild? row12112Orientation.signs box12112_20_gram451_left 0 0 2 3 (72657237722502) false = box12112_20_gram452_left := by decide +kernel

private def box12112_20_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram451_left 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram452_right : Option (Grid 12) := box12112_20_gram452_rightRows.map Grid.ofRows
private theorem box12112_20_gram452_right_eq : splitChild? row12112Orientation.signs box12112_20_gram451_left 0 0 2 3 (72657237722502) true = box12112_20_gram452_right := by decide +kernel

private def box12112_20_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram452_left.bind (run row12112Orientation.signs 10 0x86737632728372818132b1657283815251322130))).map Grid.toRows)
private def box12112_20_gram453_run0 : Option (Grid 12) := box12112_20_gram453_run0Rows.map Grid.ofRows
private theorem box12112_20_gram453_run0_eq : (box12112_20_gram452_left.bind (run row12112Orientation.signs 10 0x86737632728372818132b1657283815251322130)) = box12112_20_gram453_run0 := by decide +kernel

private theorem box12112_20_gram453_run : box12112_20_gram452_left.bind (run row12112Orientation.signs 10 0x86737632728372818132b1657283815251322130) = box12112_20_gram453_run0 :=
  box12112_20_gram453_run0_eq

private def box12112_20_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram453_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram453_left : Option (Grid 12) := box12112_20_gram453_leftRows.map Grid.ofRows
private theorem box12112_20_gram453_left_eq : splitChild? row12112Orientation.signs box12112_20_gram453_run0 0 0 3 6 (5707186192698) false = box12112_20_gram453_left := by decide +kernel

private def box12112_20_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram453_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram453_right : Option (Grid 12) := box12112_20_gram453_rightRows.map Grid.ofRows
private theorem box12112_20_gram453_right_eq : splitChild? row12112Orientation.signs box12112_20_gram453_run0 0 0 3 6 (5707186192698) true = box12112_20_gram453_right := by decide +kernel

private def box12112_20_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram453_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132))).map Grid.toRows)
private def box12112_20_gram454_run0 : Option (Grid 12) := box12112_20_gram454_run0Rows.map Grid.ofRows
private theorem box12112_20_gram454_run0_eq : (box12112_20_gram453_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132)) = box12112_20_gram454_run0 := by decide +kernel

private theorem box12112_20_gram454_run : box12112_20_gram453_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2636132) = box12112_20_gram454_run0 :=
  box12112_20_gram454_run0_eq

private def box12112_20_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram454_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram454_left : Option (Grid 12) := box12112_20_gram454_leftRows.map Grid.ofRows
private theorem box12112_20_gram454_left_eq : splitChild? row12112Orientation.signs box12112_20_gram454_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram454_left := by decide +kernel

private def box12112_20_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram454_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram454_right : Option (Grid 12) := box12112_20_gram454_rightRows.map Grid.ofRows
private theorem box12112_20_gram454_right_eq : splitChild? row12112Orientation.signs box12112_20_gram454_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram454_right := by decide +kernel

private def box12112_20_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram454_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251baa152b132a251b1a5a285b563b372a152a8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b3726532a1947283b263538291825182b3728132))).map Grid.toRows)
private def box12112_20_gram455_run0 : Option (Grid 12) := box12112_20_gram455_run0Rows.map Grid.ofRows
private theorem box12112_20_gram455_run0_eq : (box12112_20_gram454_left.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251baa152b132a251b1a5a285b563b372a152a8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b3726532a1947283b263538291825182b3728132)) = box12112_20_gram455_run0 := by decide +kernel

private def box12112_20_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram455_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491828152))).map Grid.toRows)
private def box12112_20_gram455_run32 : Option (Grid 12) := box12112_20_gram455_run32Rows.map Grid.ofRows
private theorem box12112_20_gram455_run32_eq : (box12112_20_gram455_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491828152)) = box12112_20_gram455_run32 := by decide +kernel

private theorem box12112_20_gram455_run : box12112_20_gram454_left.bind (run row12112Orientation.signs 36 0xb1a5a1949182815251baa152b132a251b1a5a285b563b372a152a8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b3726532a1947283b263538291825182b3728132) = box12112_20_gram455_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949182815251baa152b132a251b1a5a285b563b372a152a8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b3726532a1947283b263538291825182b3728132 box12112_20_gram455_run0_eq (box12112_20_gram455_run32_eq)

def box12112_20_gram455 : Tree 12 := .close 36 0xb1a5a1949182815251baa152b132a251b1a5a285b563b372a152a8b5a285b873b563b263b372b832a8b5b873b563b263b372b263b3726532a1947283b263538291825182b3728132
private theorem box12112_20_gram455_checked : box12112_20_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram455_run (by decide +kernel)

private def box12112_20_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram454_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_20_gram456_run0 : Option (Grid 12) := box12112_20_gram456_run0Rows.map Grid.ofRows
private theorem box12112_20_gram456_run0_eq : (box12112_20_gram454_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_20_gram456_run0 := by decide +kernel

private theorem box12112_20_gram456_run : box12112_20_gram454_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_20_gram456_run0 :=
  box12112_20_gram456_run0_eq

def box12112_20_gram456 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_20_gram456_checked : box12112_20_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram456_run (by decide +kernel)

def box12112_20_gram454 : Tree 12 := .split 6 0xb263b372b263b372b2636132 2 8 (-104582511931713) box12112_20_gram455 box12112_20_gram456
private theorem box12112_20_gram454_checked : box12112_20_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram454_run box12112_20_gram454_left_eq box12112_20_gram454_right_eq box12112_20_gram455_checked box12112_20_gram456_checked

private def box12112_20_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram453_right.bind (run row12112Orientation.signs 32 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b263b3726532b2637263b37276b3b263b372b2637263b372538676b3b263b372b263b372b263b3726532b26386326132))).map Grid.toRows)
private def box12112_20_gram457_run0 : Option (Grid 12) := box12112_20_gram457_run0Rows.map Grid.ofRows
private theorem box12112_20_gram457_run0_eq : (box12112_20_gram453_right.bind (run row12112Orientation.signs 32 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b263b3726532b2637263b37276b3b263b372b2637263b372538676b3b263b372b263b372b263b3726532b26386326132)) = box12112_20_gram457_run0 := by decide +kernel

private def box12112_20_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram457_run0.bind (run row12112Orientation.signs 17 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132))).map Grid.toRows)
private def box12112_20_gram457_run32 : Option (Grid 12) := box12112_20_gram457_run32Rows.map Grid.ofRows
private theorem box12112_20_gram457_run32_eq : (box12112_20_gram457_run0.bind (run row12112Orientation.signs 17 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132)) = box12112_20_gram457_run32 := by decide +kernel

private theorem box12112_20_gram457_run : box12112_20_gram453_right.bind (run row12112Orientation.signs 49 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b263b3726532b2637263b37276b3b263b372b2637263b372538676b3b263b372b263b372b263b3726532b26386326132) = box12112_20_gram457_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b263b3726532b2637263b37276b3b263b372b2637263b372538676b3b263b372b263b372b263b3726532b26386326132 box12112_20_gram457_run0_eq (box12112_20_gram457_run32_eq)

private def box12112_20_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram457_run32 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram457_left : Option (Grid 12) := box12112_20_gram457_leftRows.map Grid.ofRows
private theorem box12112_20_gram457_left_eq : splitChild? row12112Orientation.signs box12112_20_gram457_run32 0 0 2 8 (-104582511931713) false = box12112_20_gram457_left := by decide +kernel

private def box12112_20_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram457_run32 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram457_right : Option (Grid 12) := box12112_20_gram457_rightRows.map Grid.ofRows
private theorem box12112_20_gram457_right_eq : splitChild? row12112Orientation.signs box12112_20_gram457_run32 0 0 2 8 (-104582511931713) true = box12112_20_gram457_right := by decide +kernel

private def box12112_20_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram457_left.bind (run row12112Orientation.signs 12 0xb1a5a1949182815251bab1a5a19491825182a152b1328132))).map Grid.toRows)
private def box12112_20_gram458_run0 : Option (Grid 12) := box12112_20_gram458_run0Rows.map Grid.ofRows
private theorem box12112_20_gram458_run0_eq : (box12112_20_gram457_left.bind (run row12112Orientation.signs 12 0xb1a5a1949182815251bab1a5a19491825182a152b1328132)) = box12112_20_gram458_run0 := by decide +kernel

private theorem box12112_20_gram458_run : box12112_20_gram457_left.bind (run row12112Orientation.signs 12 0xb1a5a1949182815251bab1a5a19491825182a152b1328132) = box12112_20_gram458_run0 :=
  box12112_20_gram458_run0_eq

def box12112_20_gram458 : Tree 12 := .close 12 0xb1a5a1949182815251bab1a5a19491825182a152b1328132
private theorem box12112_20_gram458_checked : box12112_20_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram457_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram458_run (by decide +kernel)

private def box12112_20_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram457_right.bind (run row12112Orientation.signs 27 0x418284528152813254b142b18461546182514251325151ba549695865386b1a5a194b5636582538291825182b372a1528632b1328132))).map Grid.toRows)
private def box12112_20_gram459_run0 : Option (Grid 12) := box12112_20_gram459_run0Rows.map Grid.ofRows
private theorem box12112_20_gram459_run0_eq : (box12112_20_gram457_right.bind (run row12112Orientation.signs 27 0x418284528152813254b142b18461546182514251325151ba549695865386b1a5a194b5636582538291825182b372a1528632b1328132)) = box12112_20_gram459_run0 := by decide +kernel

private theorem box12112_20_gram459_run : box12112_20_gram457_right.bind (run row12112Orientation.signs 27 0x418284528152813254b142b18461546182514251325151ba549695865386b1a5a194b5636582538291825182b372a1528632b1328132) = box12112_20_gram459_run0 :=
  box12112_20_gram459_run0_eq

def box12112_20_gram459 : Tree 12 := .close 27 0x418284528152813254b142b18461546182514251325151ba549695865386b1a5a194b5636582538291825182b372a1528632b1328132
private theorem box12112_20_gram459_checked : box12112_20_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram459_run (by decide +kernel)

def box12112_20_gram457 : Tree 12 := .split 49 0xa285b2637263b372a8b576b3b873b863b563b2637263b37276b3b2637263b3725132538676b3b2637263b3726532538676b3b263b3726532b2637263b37276b3b263b372b2637263b372538676b3b263b372b263b372b263b3726532b26386326132 2 8 (-104582511931713) box12112_20_gram458 box12112_20_gram459
private theorem box12112_20_gram457_checked : box12112_20_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram457_run box12112_20_gram457_left_eq box12112_20_gram457_right_eq box12112_20_gram458_checked box12112_20_gram459_checked

def box12112_20_gram453 : Tree 12 := .split 10 0x86737632728372818132b1657283815251322130 3 6 (5707186192698) box12112_20_gram454 box12112_20_gram457
private theorem box12112_20_gram453_checked : box12112_20_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram453_run box12112_20_gram453_left_eq box12112_20_gram453_right_eq box12112_20_gram454_checked box12112_20_gram457_checked

private def box12112_20_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram452_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130))).map Grid.toRows)
private def box12112_20_gram460_run0 : Option (Grid 12) := box12112_20_gram460_run0Rows.map Grid.ofRows
private theorem box12112_20_gram460_run0_eq : (box12112_20_gram452_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130)) = box12112_20_gram460_run0 := by decide +kernel

private theorem box12112_20_gram460_run : box12112_20_gram452_right.bind (run row12112Orientation.signs 6 0x927175217283513272302130) = box12112_20_gram460_run0 :=
  box12112_20_gram460_run0_eq

private def box12112_20_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram460_run0 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram460_left : Option (Grid 12) := box12112_20_gram460_leftRows.map Grid.ofRows
private theorem box12112_20_gram460_left_eq : splitChild? row12112Orientation.signs box12112_20_gram460_run0 0 0 3 6 (5707186192698) false = box12112_20_gram460_left := by decide +kernel

private def box12112_20_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram460_run0 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram460_right : Option (Grid 12) := box12112_20_gram460_rightRows.map Grid.ofRows
private theorem box12112_20_gram460_right_eq : splitChild? row12112Orientation.signs box12112_20_gram460_run0 0 0 3 6 (5707186192698) true = box12112_20_gram460_right := by decide +kernel

private def box12112_20_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram460_left.bind (run row12112Orientation.signs 4 0xb162867393626032))).map Grid.toRows)
private def box12112_20_gram461_run0 : Option (Grid 12) := box12112_20_gram461_run0Rows.map Grid.ofRows
private theorem box12112_20_gram461_run0_eq : (box12112_20_gram460_left.bind (run row12112Orientation.signs 4 0xb162867393626032)) = box12112_20_gram461_run0 := by decide +kernel

private theorem box12112_20_gram461_run : box12112_20_gram460_left.bind (run row12112Orientation.signs 4 0xb162867393626032) = box12112_20_gram461_run0 :=
  box12112_20_gram461_run0_eq

private def box12112_20_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram461_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram461_left : Option (Grid 12) := box12112_20_gram461_leftRows.map Grid.ofRows
private theorem box12112_20_gram461_left_eq : splitChild? row12112Orientation.signs box12112_20_gram461_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram461_left := by decide +kernel

private def box12112_20_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram461_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram461_right : Option (Grid 12) := box12112_20_gram461_rightRows.map Grid.ofRows
private theorem box12112_20_gram461_right_eq : splitChild? row12112Orientation.signs box12112_20_gram461_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram461_right := by decide +kernel

private def box12112_20_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram461_left.bind (run row12112Orientation.signs 9 0xb387b860b063728575217283918386328132))).map Grid.toRows)
private def box12112_20_gram462_run0 : Option (Grid 12) := box12112_20_gram462_run0Rows.map Grid.ofRows
private theorem box12112_20_gram462_run0_eq : (box12112_20_gram461_left.bind (run row12112Orientation.signs 9 0xb387b860b063728575217283918386328132)) = box12112_20_gram462_run0 := by decide +kernel

private theorem box12112_20_gram462_run : box12112_20_gram461_left.bind (run row12112Orientation.signs 9 0xb387b860b063728575217283918386328132) = box12112_20_gram462_run0 :=
  box12112_20_gram462_run0_eq

private def box12112_20_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram462_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram462_left : Option (Grid 12) := box12112_20_gram462_leftRows.map Grid.ofRows
private theorem box12112_20_gram462_left_eq : splitChild? row12112Orientation.signs box12112_20_gram462_run0 0 0 2 3 (80699157532211) false = box12112_20_gram462_left := by decide +kernel

private def box12112_20_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram462_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram462_right : Option (Grid 12) := box12112_20_gram462_rightRows.map Grid.ofRows
private theorem box12112_20_gram462_right_eq : splitChild? row12112Orientation.signs box12112_20_gram462_run0 0 0 2 3 (80699157532211) true = box12112_20_gram462_right := by decide +kernel

private def box12112_20_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram462_left.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a982b37293629271a251a1949183b2635182b3726532813271327283b2635382815251322130))).map Grid.toRows)
private def box12112_20_gram463_run0 : Option (Grid 12) := box12112_20_gram463_run0Rows.map Grid.ofRows
private theorem box12112_20_gram463_run0_eq : (box12112_20_gram462_left.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a982b37293629271a251a1949183b2635182b3726532813271327283b2635382815251322130)) = box12112_20_gram463_run0 := by decide +kernel

private theorem box12112_20_gram463_run : box12112_20_gram462_left.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263a982b37293629271a251a1949183b2635182b3726532813271327283b2635382815251322130) = box12112_20_gram463_run0 :=
  box12112_20_gram463_run0_eq

def box12112_20_gram463 : Tree 12 := .close 25 0x21b7b1a5a1949183b563b263a982b37293629271a251a1949183b2635182b3726532813271327283b2635382815251322130
private theorem box12112_20_gram463_checked : box12112_20_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram463_run (by decide +kernel)

private def box12112_20_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram462_right.bind (run row12112Orientation.signs 14 0x82969286863292718296928672839183718381528632813292712130))).map Grid.toRows)
private def box12112_20_gram464_run0 : Option (Grid 12) := box12112_20_gram464_run0Rows.map Grid.ofRows
private theorem box12112_20_gram464_run0_eq : (box12112_20_gram462_right.bind (run row12112Orientation.signs 14 0x82969286863292718296928672839183718381528632813292712130)) = box12112_20_gram464_run0 := by decide +kernel

private theorem box12112_20_gram464_run : box12112_20_gram462_right.bind (run row12112Orientation.signs 14 0x82969286863292718296928672839183718381528632813292712130) = box12112_20_gram464_run0 :=
  box12112_20_gram464_run0_eq

def box12112_20_gram464 : Tree 12 := .close 14 0x82969286863292718296928672839183718381528632813292712130
private theorem box12112_20_gram464_checked : box12112_20_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram464_run (by decide +kernel)

def box12112_20_gram462 : Tree 12 := .split 9 0xb387b860b063728575217283918386328132 2 3 (80699157532211) box12112_20_gram463 box12112_20_gram464
private theorem box12112_20_gram462_checked : box12112_20_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram462_run box12112_20_gram462_left_eq box12112_20_gram462_right_eq box12112_20_gram463_checked box12112_20_gram464_checked

private def box12112_20_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram461_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b27676838632728386526532728575835382))).map Grid.toRows)
private def box12112_20_gram465_run0 : Option (Grid 12) := box12112_20_gram465_run0Rows.map Grid.ofRows
private theorem box12112_20_gram465_run0_eq : (box12112_20_gram461_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b27676838632728386526532728575835382)) = box12112_20_gram465_run0 := by decide +kernel

private theorem box12112_20_gram465_run : box12112_20_gram461_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b27676838632728386526532728575835382) = box12112_20_gram465_run0 :=
  box12112_20_gram465_run0_eq

private def box12112_20_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram465_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram465_left : Option (Grid 12) := box12112_20_gram465_leftRows.map Grid.ofRows
private theorem box12112_20_gram465_left_eq : splitChild? row12112Orientation.signs box12112_20_gram465_run0 0 0 2 3 (80699157532211) false = box12112_20_gram465_left := by decide +kernel

private def box12112_20_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram465_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram465_right : Option (Grid 12) := box12112_20_gram465_rightRows.map Grid.ofRows
private theorem box12112_20_gram465_right_eq : splitChild? row12112Orientation.signs box12112_20_gram465_run0 0 0 2 3 (80699157532211) true = box12112_20_gram465_right := by decide +kernel

private def box12112_20_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram465_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132))).map Grid.toRows)
private def box12112_20_gram466_run0 : Option (Grid 12) := box12112_20_gram466_run0Rows.map Grid.ofRows
private theorem box12112_20_gram466_run0_eq : (box12112_20_gram465_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132)) = box12112_20_gram466_run0 := by decide +kernel

private theorem box12112_20_gram466_run : box12112_20_gram465_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132) = box12112_20_gram466_run0 :=
  box12112_20_gram466_run0_eq

def box12112_20_gram466 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132
private theorem box12112_20_gram466_checked : box12112_20_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram465_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram466_run (by decide +kernel)

private def box12112_20_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram465_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293626532813251322130))).map Grid.toRows)
private def box12112_20_gram467_run0 : Option (Grid 12) := box12112_20_gram467_run0Rows.map Grid.ofRows
private theorem box12112_20_gram467_run0_eq : (box12112_20_gram465_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293626532813251322130)) = box12112_20_gram467_run0 := by decide +kernel

private theorem box12112_20_gram467_run : box12112_20_gram465_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293626532813251322130) = box12112_20_gram467_run0 :=
  box12112_20_gram467_run0_eq

def box12112_20_gram467 : Tree 12 := .close 17 0x21b7b1a5a194728391837183b563b263658253825182b37293626532813251322130
private theorem box12112_20_gram467_checked : box12112_20_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram467_run (by decide +kernel)

def box12112_20_gram465 : Tree 12 := .split 13 0xb263b372b263b372b27676838632728386526532728575835382 2 3 (80699157532211) box12112_20_gram466 box12112_20_gram467
private theorem box12112_20_gram465_checked : box12112_20_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram465_run box12112_20_gram465_left_eq box12112_20_gram465_right_eq box12112_20_gram466_checked box12112_20_gram467_checked

def box12112_20_gram461 : Tree 12 := .split 4 0xb162867393626032 2 8 (-104582511931713) box12112_20_gram462 box12112_20_gram465
private theorem box12112_20_gram461_checked : box12112_20_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram461_run box12112_20_gram461_left_eq box12112_20_gram461_right_eq box12112_20_gram462_checked box12112_20_gram465_checked

private def box12112_20_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram460_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032))).map Grid.toRows)
private def box12112_20_gram468_run0 : Option (Grid 12) := box12112_20_gram468_run0Rows.map Grid.ofRows
private theorem box12112_20_gram468_run0_eq : (box12112_20_gram460_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032)) = box12112_20_gram468_run0 := by decide +kernel

private theorem box12112_20_gram468_run : box12112_20_gram460_right.bind (run row12112Orientation.signs 6 0x9362b1629062865265326032) = box12112_20_gram468_run0 :=
  box12112_20_gram468_run0_eq

private def box12112_20_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram468_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram468_left : Option (Grid 12) := box12112_20_gram468_leftRows.map Grid.ofRows
private theorem box12112_20_gram468_left_eq : splitChild? row12112Orientation.signs box12112_20_gram468_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram468_left := by decide +kernel

private def box12112_20_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram468_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram468_right : Option (Grid 12) := box12112_20_gram468_rightRows.map Grid.ofRows
private theorem box12112_20_gram468_right_eq : splitChild? row12112Orientation.signs box12112_20_gram468_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram468_right := by decide +kernel

private def box12112_20_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram468_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_20_gram469_run0 : Option (Grid 12) := box12112_20_gram469_run0Rows.map Grid.ofRows
private theorem box12112_20_gram469_run0_eq : (box12112_20_gram468_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132)) = box12112_20_gram469_run0 := by decide +kernel

private theorem box12112_20_gram469_run : box12112_20_gram468_left.bind (run row12112Orientation.signs 10 0x8690907172857063752176837283918386328132) = box12112_20_gram469_run0 :=
  box12112_20_gram469_run0_eq

private def box12112_20_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram469_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram469_left : Option (Grid 12) := box12112_20_gram469_leftRows.map Grid.ofRows
private theorem box12112_20_gram469_left_eq : splitChild? row12112Orientation.signs box12112_20_gram469_run0 0 0 2 3 (80699157532211) false = box12112_20_gram469_left := by decide +kernel

private def box12112_20_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram469_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram469_right : Option (Grid 12) := box12112_20_gram469_rightRows.map Grid.ofRows
private theorem box12112_20_gram469_right_eq : splitChild? row12112Orientation.signs box12112_20_gram469_run0 0 0 2 3 (80699157532211) true = box12112_20_gram469_right := by decide +kernel

private def box12112_20_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram469_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a9825182b3726532813271329271a251b276a19476837283918371838163538293628632613251322130))).map Grid.toRows)
private def box12112_20_gram470_run0 : Option (Grid 12) := box12112_20_gram470_run0Rows.map Grid.ofRows
private theorem box12112_20_gram470_run0_eq : (box12112_20_gram469_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a9825182b3726532813271329271a251b276a19476837283918371838163538293628632613251322130)) = box12112_20_gram470_run0 := by decide +kernel

private theorem box12112_20_gram470_run : box12112_20_gram469_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a9825182b3726532813271329271a251b276a19476837283918371838163538293628632613251322130) = box12112_20_gram470_run0 :=
  box12112_20_gram470_run0_eq

def box12112_20_gram470 : Tree 12 := .close 27 0x21b7b1a5a1949183b563b263a9825182b3726532813271329271a251b276a19476837283918371838163538293628632613251322130
private theorem box12112_20_gram470_checked : box12112_20_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram469_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram470_run (by decide +kernel)

private def box12112_20_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram469_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091838163938293629062869092869062863281326132603292712130))).map Grid.toRows)
private def box12112_20_gram471_run0 : Option (Grid 12) := box12112_20_gram471_run0Rows.map Grid.ofRows
private theorem box12112_20_gram471_run0_eq : (box12112_20_gram469_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091838163938293629062869092869062863281326132603292712130)) = box12112_20_gram471_run0 := by decide +kernel

private theorem box12112_20_gram471_run : box12112_20_gram469_right.bind (run row12112Orientation.signs 19 0x6194648384914391869091838163938293629062869092869062863281326132603292712130) = box12112_20_gram471_run0 :=
  box12112_20_gram471_run0_eq

def box12112_20_gram471 : Tree 12 := .close 19 0x6194648384914391869091838163938293629062869092869062863281326132603292712130
private theorem box12112_20_gram471_checked : box12112_20_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram469_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram471_run (by decide +kernel)

def box12112_20_gram469 : Tree 12 := .split 10 0x8690907172857063752176837283918386328132 2 3 (80699157532211) box12112_20_gram470 box12112_20_gram471
private theorem box12112_20_gram469_checked : box12112_20_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram468_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram469_run box12112_20_gram469_left_eq box12112_20_gram469_right_eq box12112_20_gram470_checked box12112_20_gram471_checked

private def box12112_20_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram468_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376763272837285768375835382))).map Grid.toRows)
private def box12112_20_gram472_run0 : Option (Grid 12) := box12112_20_gram472_run0Rows.map Grid.ofRows
private theorem box12112_20_gram472_run0_eq : (box12112_20_gram468_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376763272837285768375835382)) = box12112_20_gram472_run0 := by decide +kernel

private theorem box12112_20_gram472_run : box12112_20_gram468_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b376763272837285768375835382) = box12112_20_gram472_run0 :=
  box12112_20_gram472_run0_eq

private def box12112_20_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram472_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram472_left : Option (Grid 12) := box12112_20_gram472_leftRows.map Grid.ofRows
private theorem box12112_20_gram472_left_eq : splitChild? row12112Orientation.signs box12112_20_gram472_run0 0 0 2 3 (80699157532211) false = box12112_20_gram472_left := by decide +kernel

private def box12112_20_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram472_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram472_right : Option (Grid 12) := box12112_20_gram472_rightRows.map Grid.ofRows
private theorem box12112_20_gram472_right_eq : splitChild? row12112Orientation.signs box12112_20_gram472_run0 0 0 2 3 (80699157532211) true = box12112_20_gram472_right := by decide +kernel

private def box12112_20_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram472_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b1726532b132813271322130))).map Grid.toRows)
private def box12112_20_gram473_run0 : Option (Grid 12) := box12112_20_gram473_run0Rows.map Grid.ofRows
private theorem box12112_20_gram473_run0_eq : (box12112_20_gram472_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b1726532b132813271322130)) = box12112_20_gram473_run0 := by decide +kernel

private theorem box12112_20_gram473_run : box12112_20_gram472_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b1726532b132813271322130) = box12112_20_gram473_run0 :=
  box12112_20_gram473_run0_eq

def box12112_20_gram473 : Tree 12 := .close 13 0xb1a5a194b563538291825182b372b1726532b132813271322130
private theorem box12112_20_gram473_checked : box12112_20_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram473_run (by decide +kernel)

private def box12112_20_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram472_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194728391837183b563b2635182b372653281322130))).map Grid.toRows)
private def box12112_20_gram474_run0 : Option (Grid 12) := box12112_20_gram474_run0Rows.map Grid.ofRows
private theorem box12112_20_gram474_run0_eq : (box12112_20_gram472_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194728391837183b563b2635182b372653281322130)) = box12112_20_gram474_run0 := by decide +kernel

private theorem box12112_20_gram474_run : box12112_20_gram472_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a194728391837183b563b2635182b372653281322130) = box12112_20_gram474_run0 :=
  box12112_20_gram474_run0_eq

def box12112_20_gram474 : Tree 12 := .close 13 0x21b7b1a5a194728391837183b563b2635182b372653281322130
private theorem box12112_20_gram474_checked : box12112_20_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram474_run (by decide +kernel)

def box12112_20_gram472 : Tree 12 := .split 12 0xb263b372b263b372b263b376763272837285768375835382 2 3 (80699157532211) box12112_20_gram473 box12112_20_gram474
private theorem box12112_20_gram472_checked : box12112_20_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram468_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram472_run box12112_20_gram472_left_eq box12112_20_gram472_right_eq box12112_20_gram473_checked box12112_20_gram474_checked

def box12112_20_gram468 : Tree 12 := .split 6 0x9362b1629062865265326032 2 8 (-104582511931713) box12112_20_gram469 box12112_20_gram472
private theorem box12112_20_gram468_checked : box12112_20_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram460_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram468_run box12112_20_gram468_left_eq box12112_20_gram468_right_eq box12112_20_gram469_checked box12112_20_gram472_checked

def box12112_20_gram460 : Tree 12 := .split 6 0x927175217283513272302130 3 6 (5707186192698) box12112_20_gram461 box12112_20_gram468
private theorem box12112_20_gram460_checked : box12112_20_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram460_run box12112_20_gram460_left_eq box12112_20_gram460_right_eq box12112_20_gram461_checked box12112_20_gram468_checked

def box12112_20_gram452 : Tree 12 := .split 0 0x0 2 3 (72657237722502) box12112_20_gram453 box12112_20_gram460
private theorem box12112_20_gram452_checked : box12112_20_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram451_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram452_run box12112_20_gram452_left_eq box12112_20_gram452_right_eq box12112_20_gram453_checked box12112_20_gram460_checked

private def box12112_20_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram451_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_20_gram475_run0 : Option (Grid 12) := box12112_20_gram475_run0Rows.map Grid.ofRows
private theorem box12112_20_gram475_run0_eq : (box12112_20_gram451_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_20_gram475_run0 := by decide +kernel

private theorem box12112_20_gram475_run : box12112_20_gram451_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_20_gram475_run0 :=
  box12112_20_gram475_run0_eq

private def box12112_20_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram475_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram475_left : Option (Grid 12) := box12112_20_gram475_leftRows.map Grid.ofRows
private theorem box12112_20_gram475_left_eq : splitChild? row12112Orientation.signs box12112_20_gram475_run0 0 0 2 3 (72657237722502) false = box12112_20_gram475_left := by decide +kernel

private def box12112_20_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram475_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram475_right : Option (Grid 12) := box12112_20_gram475_rightRows.map Grid.ofRows
private theorem box12112_20_gram475_right_eq : splitChild? row12112Orientation.signs box12112_20_gram475_run0 0 0 2 3 (72657237722502) true = box12112_20_gram475_right := by decide +kernel

private def box12112_20_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram475_left.bind (run row12112Orientation.signs 10 0x8194918284619286816361828632813261322130))).map Grid.toRows)
private def box12112_20_gram476_run0 : Option (Grid 12) := box12112_20_gram476_run0Rows.map Grid.ofRows
private theorem box12112_20_gram476_run0_eq : (box12112_20_gram475_left.bind (run row12112Orientation.signs 10 0x8194918284619286816361828632813261322130)) = box12112_20_gram476_run0 := by decide +kernel

private theorem box12112_20_gram476_run : box12112_20_gram475_left.bind (run row12112Orientation.signs 10 0x8194918284619286816361828632813261322130) = box12112_20_gram476_run0 :=
  box12112_20_gram476_run0_eq

def box12112_20_gram476 : Tree 12 := .close 10 0x8194918284619286816361828632813261322130
private theorem box12112_20_gram476_checked : box12112_20_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram476_run (by decide +kernel)

private def box12112_20_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram475_right.bind (run row12112Orientation.signs 32 0xb387b832b387b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3728632b263b3728652653242107283b26372635382b162813251322130))).map Grid.toRows)
private def box12112_20_gram477_run0 : Option (Grid 12) := box12112_20_gram477_run0Rows.map Grid.ofRows
private theorem box12112_20_gram477_run0_eq : (box12112_20_gram475_right.bind (run row12112Orientation.signs 32 0xb387b832b387b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3728632b263b3728652653242107283b26372635382b162813251322130)) = box12112_20_gram477_run0 := by decide +kernel

private def box12112_20_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram477_run0.bind (run row12112Orientation.signs 12 0xb387b832b387b873b263b387b873b832b387b873b263b832))).map Grid.toRows)
private def box12112_20_gram477_run32 : Option (Grid 12) := box12112_20_gram477_run32Rows.map Grid.ofRows
private theorem box12112_20_gram477_run32_eq : (box12112_20_gram477_run0.bind (run row12112Orientation.signs 12 0xb387b832b387b873b263b387b873b832b387b873b263b832)) = box12112_20_gram477_run32 := by decide +kernel

private theorem box12112_20_gram477_run : box12112_20_gram475_right.bind (run row12112Orientation.signs 44 0xb387b832b387b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3728632b263b3728652653242107283b26372635382b162813251322130) = box12112_20_gram477_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb387b832b387b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3728632b263b3728652653242107283b26372635382b162813251322130 box12112_20_gram477_run0_eq (box12112_20_gram477_run32_eq)

private def box12112_20_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram477_run32 0 0 3 6 (5707186192698) false).map Grid.toRows)
private def box12112_20_gram477_left : Option (Grid 12) := box12112_20_gram477_leftRows.map Grid.ofRows
private theorem box12112_20_gram477_left_eq : splitChild? row12112Orientation.signs box12112_20_gram477_run32 0 0 3 6 (5707186192698) false = box12112_20_gram477_left := by decide +kernel

private def box12112_20_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram477_run32 0 0 3 6 (5707186192698) true).map Grid.toRows)
private def box12112_20_gram477_right : Option (Grid 12) := box12112_20_gram477_rightRows.map Grid.ofRows
private theorem box12112_20_gram477_right_eq : splitChild? row12112Orientation.signs box12112_20_gram477_run32 0 0 3 6 (5707186192698) true = box12112_20_gram477_right := by decide +kernel

private def box12112_20_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram477_left.bind (run row12112Orientation.signs 15 0x76b3b387b873b863b387b873b863b387b873b863b387b873b863b387b863))).map Grid.toRows)
private def box12112_20_gram478_run0 : Option (Grid 12) := box12112_20_gram478_run0Rows.map Grid.ofRows
private theorem box12112_20_gram478_run0_eq : (box12112_20_gram477_left.bind (run row12112Orientation.signs 15 0x76b3b387b873b863b387b873b863b387b873b863b387b873b863b387b863)) = box12112_20_gram478_run0 := by decide +kernel

private theorem box12112_20_gram478_run : box12112_20_gram477_left.bind (run row12112Orientation.signs 15 0x76b3b387b873b863b387b873b863b387b873b863b387b873b863b387b863) = box12112_20_gram478_run0 :=
  box12112_20_gram478_run0_eq

private def box12112_20_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram478_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram478_left : Option (Grid 12) := box12112_20_gram478_leftRows.map Grid.ofRows
private theorem box12112_20_gram478_left_eq : splitChild? row12112Orientation.signs box12112_20_gram478_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram478_left := by decide +kernel

private def box12112_20_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram478_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram478_right : Option (Grid 12) := box12112_20_gram478_rightRows.map Grid.ofRows
private theorem box12112_20_gram478_right_eq : splitChild? row12112Orientation.signs box12112_20_gram478_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram478_right := by decide +kernel

private def box12112_20_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram478_left.bind (run row12112Orientation.signs 26 0xb1a5a1949182815251bab1a5a194b56365829182a152b132a2b8b3879286a8b5b8738673b863b563b26365825382518265328132))).map Grid.toRows)
private def box12112_20_gram479_run0 : Option (Grid 12) := box12112_20_gram479_run0Rows.map Grid.ofRows
private theorem box12112_20_gram479_run0_eq : (box12112_20_gram478_left.bind (run row12112Orientation.signs 26 0xb1a5a1949182815251bab1a5a194b56365829182a152b132a2b8b3879286a8b5b8738673b863b563b26365825382518265328132)) = box12112_20_gram479_run0 := by decide +kernel

private theorem box12112_20_gram479_run : box12112_20_gram478_left.bind (run row12112Orientation.signs 26 0xb1a5a1949182815251bab1a5a194b56365829182a152b132a2b8b3879286a8b5b8738673b863b563b26365825382518265328132) = box12112_20_gram479_run0 :=
  box12112_20_gram479_run0_eq

def box12112_20_gram479 : Tree 12 := .close 26 0xb1a5a1949182815251bab1a5a194b56365829182a152b132a2b8b3879286a8b5b8738673b863b563b26365825382518265328132
private theorem box12112_20_gram479_checked : box12112_20_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram479_run (by decide +kernel)

private def box12112_20_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram478_right.bind (run row12112Orientation.signs 16 0x6194918464536582548291824251842154969586538642856182518286328132))).map Grid.toRows)
private def box12112_20_gram480_run0 : Option (Grid 12) := box12112_20_gram480_run0Rows.map Grid.ofRows
private theorem box12112_20_gram480_run0_eq : (box12112_20_gram478_right.bind (run row12112Orientation.signs 16 0x6194918464536582548291824251842154969586538642856182518286328132)) = box12112_20_gram480_run0 := by decide +kernel

private theorem box12112_20_gram480_run : box12112_20_gram478_right.bind (run row12112Orientation.signs 16 0x6194918464536582548291824251842154969586538642856182518286328132) = box12112_20_gram480_run0 :=
  box12112_20_gram480_run0_eq

def box12112_20_gram480 : Tree 12 := .close 16 0x6194918464536582548291824251842154969586538642856182518286328132
private theorem box12112_20_gram480_checked : box12112_20_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram478_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram480_run (by decide +kernel)

def box12112_20_gram478 : Tree 12 := .split 15 0x76b3b387b873b863b387b873b863b387b873b863b387b873b863b387b863 2 8 (-81674856769581) box12112_20_gram479 box12112_20_gram480
private theorem box12112_20_gram478_checked : box12112_20_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram478_run box12112_20_gram478_left_eq box12112_20_gram478_right_eq box12112_20_gram479_checked box12112_20_gram480_checked

private def box12112_20_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram477_right.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b2637263a152653271325132a2b8b3875386a8b576b3b873b863b563b26372636532b387538676b3b873b86391826532b38753869286b873b8638163863265326132))).map Grid.toRows)
private def box12112_20_gram481_run0 : Option (Grid 12) := box12112_20_gram481_run0Rows.map Grid.ofRows
private theorem box12112_20_gram481_run0_eq : (box12112_20_gram477_right.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b2637263a152653271325132a2b8b3875386a8b576b3b873b863b563b26372636532b387538676b3b873b86391826532b38753869286b873b8638163863265326132)) = box12112_20_gram481_run0 := by decide +kernel

private def box12112_20_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram481_run0.bind (run row12112Orientation.signs 29 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b263))).map Grid.toRows)
private def box12112_20_gram481_run32 : Option (Grid 12) := box12112_20_gram481_run32Rows.map Grid.ofRows
private theorem box12112_20_gram481_run32_eq : (box12112_20_gram481_run0.bind (run row12112Orientation.signs 29 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b263)) = box12112_20_gram481_run32 := by decide +kernel

private theorem box12112_20_gram481_run : box12112_20_gram477_right.bind (run row12112Orientation.signs 61 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b2637263a152653271325132a2b8b3875386a8b576b3b873b863b563b26372636532b387538676b3b873b86391826532b38753869286b873b8638163863265326132) = box12112_20_gram481_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b2637263a152653271325132a2b8b3875386a8b576b3b873b863b563b26372636532b387538676b3b873b86391826532b38753869286b873b8638163863265326132 box12112_20_gram481_run0_eq (box12112_20_gram481_run32_eq)

def box12112_20_gram481 : Tree 12 := .close 61 0x324142a543b2425151baa2b8b3875496a8b542a5b873b863b563b2639582a1526532b13251329271a2b8b3875386a8b591a4b873b863b563b2637263a152653271325132a2b8b3875386a8b576b3b873b863b563b26372636532b387538676b3b873b86391826532b38753869286b873b8638163863265326132
private theorem box12112_20_gram481_checked : box12112_20_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram481_run (by decide +kernel)

def box12112_20_gram477 : Tree 12 := .split 44 0xb387b832b387b873b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b372b263b3728632b263b3728652653242107283b26372635382b162813251322130 3 6 (5707186192698) box12112_20_gram478 box12112_20_gram481
private theorem box12112_20_gram477_checked : box12112_20_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram477_run box12112_20_gram477_left_eq box12112_20_gram477_right_eq box12112_20_gram478_checked box12112_20_gram481_checked

def box12112_20_gram475 : Tree 12 := .split 1 0x8652 2 3 (72657237722502) box12112_20_gram476 box12112_20_gram477
private theorem box12112_20_gram475_checked : box12112_20_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram451_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram475_run box12112_20_gram475_left_eq box12112_20_gram475_right_eq box12112_20_gram476_checked box12112_20_gram477_checked

def box12112_20_gram451 : Tree 12 := .split 3 0x512050636532 2 8 (-93128684350647) box12112_20_gram452 box12112_20_gram475
theorem box12112_20_gram451_checked : box12112_20_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram451_run box12112_20_gram451_left_eq box12112_20_gram451_right_eq box12112_20_gram452_checked box12112_20_gram475_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
