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
private def box12112_20_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram413_left.bind (run row12112Orientation.signs 4 0xb263726350636532))).map Grid.toRows)
private def box12112_20_gram414_run0 : Option (Grid 12) := box12112_20_gram414_run0Rows.map Grid.ofRows
private theorem box12112_20_gram414_run0_eq : (box12112_20_gram413_left.bind (run row12112Orientation.signs 4 0xb263726350636532)) = box12112_20_gram414_run0 := by decide +kernel

private theorem box12112_20_gram414_run : box12112_20_gram413_left.bind (run row12112Orientation.signs 4 0xb263726350636532) = box12112_20_gram414_run0 :=
  box12112_20_gram414_run0_eq

private def box12112_20_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram414_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram414_left : Option (Grid 12) := box12112_20_gram414_leftRows.map Grid.ofRows
private theorem box12112_20_gram414_left_eq : splitChild? row12112Orientation.signs box12112_20_gram414_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram414_left := by decide +kernel

private def box12112_20_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram414_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram414_right : Option (Grid 12) := box12112_20_gram414_rightRows.map Grid.ofRows
private theorem box12112_20_gram414_right_eq : splitChild? row12112Orientation.signs box12112_20_gram414_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram414_right := by decide +kernel

private def box12112_20_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram414_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_20_gram415_run0 : Option (Grid 12) := box12112_20_gram415_run0Rows.map Grid.ofRows
private theorem box12112_20_gram415_run0_eq : (box12112_20_gram414_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_20_gram415_run0 := by decide +kernel

private theorem box12112_20_gram415_run : box12112_20_gram414_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_20_gram415_run0 :=
  box12112_20_gram415_run0_eq

private def box12112_20_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram415_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram415_left : Option (Grid 12) := box12112_20_gram415_leftRows.map Grid.ofRows
private theorem box12112_20_gram415_left_eq : splitChild? row12112Orientation.signs box12112_20_gram415_run0 0 0 2 3 (72657237722502) false = box12112_20_gram415_left := by decide +kernel

private def box12112_20_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram415_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram415_right : Option (Grid 12) := box12112_20_gram415_rightRows.map Grid.ofRows
private theorem box12112_20_gram415_right_eq : splitChild? row12112Orientation.signs box12112_20_gram415_run0 0 0 2 3 (72657237722502) true = box12112_20_gram415_right := by decide +kernel

private def box12112_20_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram415_left.bind (run row12112Orientation.signs 7 0x8652653272835382815251322130))).map Grid.toRows)
private def box12112_20_gram416_run0 : Option (Grid 12) := box12112_20_gram416_run0Rows.map Grid.ofRows
private theorem box12112_20_gram416_run0_eq : (box12112_20_gram415_left.bind (run row12112Orientation.signs 7 0x8652653272835382815251322130)) = box12112_20_gram416_run0 := by decide +kernel

private theorem box12112_20_gram416_run : box12112_20_gram415_left.bind (run row12112Orientation.signs 7 0x8652653272835382815251322130) = box12112_20_gram416_run0 :=
  box12112_20_gram416_run0_eq

private def box12112_20_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram416_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram416_left : Option (Grid 12) := box12112_20_gram416_leftRows.map Grid.ofRows
private theorem box12112_20_gram416_left_eq : splitChild? row12112Orientation.signs box12112_20_gram416_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram416_left := by decide +kernel

private def box12112_20_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram416_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram416_right : Option (Grid 12) := box12112_20_gram416_rightRows.map Grid.ofRows
private theorem box12112_20_gram416_right_eq : splitChild? row12112Orientation.signs box12112_20_gram416_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram416_right := by decide +kernel

private def box12112_20_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram416_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532))).map Grid.toRows)
private def box12112_20_gram417_run0 : Option (Grid 12) := box12112_20_gram417_run0Rows.map Grid.ofRows
private theorem box12112_20_gram417_run0_eq : (box12112_20_gram416_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532)) = box12112_20_gram417_run0 := by decide +kernel

private theorem box12112_20_gram417_run : box12112_20_gram416_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532) = box12112_20_gram417_run0 :=
  box12112_20_gram417_run0_eq

private def box12112_20_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram417_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram417_left : Option (Grid 12) := box12112_20_gram417_leftRows.map Grid.ofRows
private theorem box12112_20_gram417_left_eq : splitChild? row12112Orientation.signs box12112_20_gram417_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram417_left := by decide +kernel

private def box12112_20_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram417_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram417_right : Option (Grid 12) := box12112_20_gram417_rightRows.map Grid.ofRows
private theorem box12112_20_gram417_right_eq : splitChild? row12112Orientation.signs box12112_20_gram417_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram417_right := by decide +kernel

private def box12112_20_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram417_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721b321a8b5b1a5b873b563b263b372b821b321b1a5b563b263b372b172b263b3729271a251a194b2639182b372928672837183b263658253825182b37286328132))).map Grid.toRows)
private def box12112_20_gram418_run0 : Option (Grid 12) := box12112_20_gram418_run0Rows.map Grid.ofRows
private theorem box12112_20_gram418_run0_eq : (box12112_20_gram417_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721b321a8b5b1a5b873b563b263b372b821b321b1a5b563b263b372b172b263b3729271a251a194b2639182b372928672837183b263658253825182b37286328132)) = box12112_20_gram418_run0 := by decide +kernel

private def box12112_20_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram418_run0.bind (run row12112Orientation.signs 20 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721))).map Grid.toRows)
private def box12112_20_gram418_run32 : Option (Grid 12) := box12112_20_gram418_run32Rows.map Grid.ofRows
private theorem box12112_20_gram418_run32_eq : (box12112_20_gram418_run0.bind (run row12112Orientation.signs 20 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721)) = box12112_20_gram418_run32 := by decide +kernel

private theorem box12112_20_gram418_run : box12112_20_gram417_left.bind (run row12112Orientation.signs 52 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721b321a8b5b1a5b873b563b263b372b821b321b1a5b563b263b372b172b263b3729271a251a194b2639182b372928672837183b263658253825182b37286328132) = box12112_20_gram418_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721b321a8b5b1a5b873b563b263b372b821b321b1a5b563b263b372b172b263b3729271a251a194b2639182b372928672837183b263658253825182b37286328132 box12112_20_gram418_run0_eq (box12112_20_gram418_run32_eq)

def box12112_20_gram418 : Tree 12 := .close 52 0xb1a5a194b5a3b563a9829182a2b1a251a821a321a3b8a3b7928686b3b873a182b372b132a821a721b321a8b5b1a5b873b563b263b372b821b321b1a5b563b263b372b172b263b3729271a251a194b2639182b372928672837183b263658253825182b37286328132
private theorem box12112_20_gram418_checked : box12112_20_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram418_run (by decide +kernel)

private def box12112_20_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram417_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b37272835382))).map Grid.toRows)
private def box12112_20_gram419_run0 : Option (Grid 12) := box12112_20_gram419_run0Rows.map Grid.ofRows
private theorem box12112_20_gram419_run0_eq : (box12112_20_gram417_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b37272835382)) = box12112_20_gram419_run0 := by decide +kernel

private theorem box12112_20_gram419_run : box12112_20_gram417_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263b37272835382) = box12112_20_gram419_run0 :=
  box12112_20_gram419_run0_eq

private def box12112_20_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram419_run0 0 0 2 3 (64615317912793) false).map Grid.toRows)
private def box12112_20_gram419_left : Option (Grid 12) := box12112_20_gram419_leftRows.map Grid.ofRows
private theorem box12112_20_gram419_left_eq : splitChild? row12112Orientation.signs box12112_20_gram419_run0 0 0 2 3 (64615317912793) false = box12112_20_gram419_left := by decide +kernel

private def box12112_20_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram419_run0 0 0 2 3 (64615317912793) true).map Grid.toRows)
private def box12112_20_gram419_right : Option (Grid 12) := box12112_20_gram419_rightRows.map Grid.ofRows
private theorem box12112_20_gram419_right_eq : splitChild? row12112Orientation.signs box12112_20_gram419_run0 0 0 2 3 (64615317912793) true = box12112_20_gram419_right := by decide +kernel

private def box12112_20_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram419_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_20_gram420_run0 : Option (Grid 12) := box12112_20_gram420_run0Rows.map Grid.ofRows
private theorem box12112_20_gram420_run0_eq : (box12112_20_gram419_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_20_gram420_run0 := by decide +kernel

private theorem box12112_20_gram420_run : box12112_20_gram419_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_20_gram420_run0 :=
  box12112_20_gram420_run0_eq

def box12112_20_gram420 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_20_gram420_checked : box12112_20_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram420_run (by decide +kernel)

private def box12112_20_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram419_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391826532813251322130))).map Grid.toRows)
private def box12112_20_gram421_run0 : Option (Grid 12) := box12112_20_gram421_run0Rows.map Grid.ofRows
private theorem box12112_20_gram421_run0_eq : (box12112_20_gram419_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391826532813251322130)) = box12112_20_gram421_run0 := by decide +kernel

private theorem box12112_20_gram421_run : box12112_20_gram419_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56391826532813251322130) = box12112_20_gram421_run0 :=
  box12112_20_gram421_run0_eq

def box12112_20_gram421 : Tree 12 := .close 11 0x21b7b1a5a19472837183b56391826532813251322130
private theorem box12112_20_gram421_checked : box12112_20_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram421_run (by decide +kernel)

def box12112_20_gram419 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263b37272835382 2 3 (64615317912793) box12112_20_gram420 box12112_20_gram421
private theorem box12112_20_gram419_checked : box12112_20_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram419_run box12112_20_gram419_left_eq box12112_20_gram419_right_eq box12112_20_gram420_checked box12112_20_gram421_checked

def box12112_20_gram417 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b276b165768386326532 2 8 (-104582511931713) box12112_20_gram418 box12112_20_gram419
private theorem box12112_20_gram417_checked : box12112_20_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram417_run box12112_20_gram417_left_eq box12112_20_gram417_right_eq box12112_20_gram418_checked box12112_20_gram419_checked

private def box12112_20_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram416_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376b16576837632))).map Grid.toRows)
private def box12112_20_gram422_run0 : Option (Grid 12) := box12112_20_gram422_run0Rows.map Grid.ofRows
private theorem box12112_20_gram422_run0_eq : (box12112_20_gram416_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376b16576837632)) = box12112_20_gram422_run0 := by decide +kernel

private theorem box12112_20_gram422_run : box12112_20_gram416_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b376b16576837632) = box12112_20_gram422_run0 :=
  box12112_20_gram422_run0_eq

private def box12112_20_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram422_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram422_left : Option (Grid 12) := box12112_20_gram422_leftRows.map Grid.ofRows
private theorem box12112_20_gram422_left_eq : splitChild? row12112Orientation.signs box12112_20_gram422_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram422_left := by decide +kernel

private def box12112_20_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram422_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram422_right : Option (Grid 12) := box12112_20_gram422_rightRows.map Grid.ofRows
private theorem box12112_20_gram422_right_eq : splitChild? row12112Orientation.signs box12112_20_gram422_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram422_right := by decide +kernel

private def box12112_20_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram422_left.bind (run row12112Orientation.signs 3 0xb263b3727283))).map Grid.toRows)
private def box12112_20_gram423_run0 : Option (Grid 12) := box12112_20_gram423_run0Rows.map Grid.ofRows
private theorem box12112_20_gram423_run0_eq : (box12112_20_gram422_left.bind (run row12112Orientation.signs 3 0xb263b3727283)) = box12112_20_gram423_run0 := by decide +kernel

private theorem box12112_20_gram423_run : box12112_20_gram422_left.bind (run row12112Orientation.signs 3 0xb263b3727283) = box12112_20_gram423_run0 :=
  box12112_20_gram423_run0_eq

private def box12112_20_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram423_run0 0 0 2 3 (64615317912793) false).map Grid.toRows)
private def box12112_20_gram423_left : Option (Grid 12) := box12112_20_gram423_leftRows.map Grid.ofRows
private theorem box12112_20_gram423_left_eq : splitChild? row12112Orientation.signs box12112_20_gram423_run0 0 0 2 3 (64615317912793) false = box12112_20_gram423_left := by decide +kernel

private def box12112_20_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram423_run0 0 0 2 3 (64615317912793) true).map Grid.toRows)
private def box12112_20_gram423_right : Option (Grid 12) := box12112_20_gram423_rightRows.map Grid.ofRows
private theorem box12112_20_gram423_right_eq : splitChild? row12112Orientation.signs box12112_20_gram423_run0 0 0 2 3 (64615317912793) true = box12112_20_gram423_right := by decide +kernel

private def box12112_20_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram423_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130))).map Grid.toRows)
private def box12112_20_gram424_run0 : Option (Grid 12) := box12112_20_gram424_run0Rows.map Grid.ofRows
private theorem box12112_20_gram424_run0_eq : (box12112_20_gram423_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130)) = box12112_20_gram424_run0 := by decide +kernel

private theorem box12112_20_gram424_run : box12112_20_gram423_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563658253829182518286326532b13281322130) = box12112_20_gram424_run0 :=
  box12112_20_gram424_run0_eq

def box12112_20_gram424 : Tree 12 := .close 12 0xb1a5a194b563658253829182518286326532b13281322130
private theorem box12112_20_gram424_checked : box12112_20_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram424_run (by decide +kernel)

private def box12112_20_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram423_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b37293628632b1328132513292712130))).map Grid.toRows)
private def box12112_20_gram425_run0 : Option (Grid 12) := box12112_20_gram425_run0Rows.map Grid.ofRows
private theorem box12112_20_gram425_run0_eq : (box12112_20_gram423_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b37293628632b1328132513292712130)) = box12112_20_gram425_run0 := by decide +kernel

private theorem box12112_20_gram425_run : box12112_20_gram423_right.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b37293628632b1328132513292712130) = box12112_20_gram425_run0 :=
  box12112_20_gram425_run0_eq

def box12112_20_gram425 : Tree 12 := .close 15 0xb1a5a1949183b563658253825182b37293628632b1328132513292712130
private theorem box12112_20_gram425_checked : box12112_20_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram423_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram425_run (by decide +kernel)

def box12112_20_gram423 : Tree 12 := .split 3 0xb263b3727283 2 3 (64615317912793) box12112_20_gram424 box12112_20_gram425
private theorem box12112_20_gram423_checked : box12112_20_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram423_run box12112_20_gram423_left_eq box12112_20_gram423_right_eq box12112_20_gram424_checked box12112_20_gram425_checked

private def box12112_20_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram422_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251bab1a5b563a182b132a251b387a8b5a285b873b863b563b263a182b3726532a251a8b5a1947283b873b863b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_20_gram426_run0 : Option (Grid 12) := box12112_20_gram426_run0Rows.map Grid.ofRows
private theorem box12112_20_gram426_run0_eq : (box12112_20_gram422_right.bind (run row12112Orientation.signs 32 0xb1a5a1949182815251bab1a5b563a182b132a251b387a8b5a285b873b863b563b263a182b3726532a251a8b5a1947283b873b863b563b2636582538291825182b37286328132)) = box12112_20_gram426_run0 := by decide +kernel

private def box12112_20_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram426_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949182))).map Grid.toRows)
private def box12112_20_gram426_run32 : Option (Grid 12) := box12112_20_gram426_run32Rows.map Grid.ofRows
private theorem box12112_20_gram426_run32_eq : (box12112_20_gram426_run0.bind (run row12112Orientation.signs 3 0xb1a5a1949182)) = box12112_20_gram426_run32 := by decide +kernel

private theorem box12112_20_gram426_run : box12112_20_gram422_right.bind (run row12112Orientation.signs 35 0xb1a5a1949182815251bab1a5b563a182b132a251b387a8b5a285b873b863b563b263a182b3726532a251a8b5a1947283b873b863b563b2636582538291825182b37286328132) = box12112_20_gram426_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a1949182815251bab1a5b563a182b132a251b387a8b5a285b873b863b563b263a182b3726532a251a8b5a1947283b873b863b563b2636582538291825182b37286328132 box12112_20_gram426_run0_eq (box12112_20_gram426_run32_eq)

def box12112_20_gram426 : Tree 12 := .close 35 0xb1a5a1949182815251bab1a5b563a182b132a251b387a8b5a285b873b863b563b263a182b3726532a251a8b5a1947283b873b863b563b2636582538291825182b37286328132
private theorem box12112_20_gram426_checked : box12112_20_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram426_run (by decide +kernel)

def box12112_20_gram422 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b376b16576837632 2 8 (-104582511931713) box12112_20_gram423 box12112_20_gram426
private theorem box12112_20_gram422_checked : box12112_20_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram422_run box12112_20_gram422_left_eq box12112_20_gram422_right_eq box12112_20_gram423_checked box12112_20_gram426_checked

def box12112_20_gram416 : Tree 12 := .split 7 0x8652653272835382815251322130 3 6 (-18052787215374) box12112_20_gram417 box12112_20_gram422
private theorem box12112_20_gram416_checked : box12112_20_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram415_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram416_run box12112_20_gram416_left_eq box12112_20_gram416_right_eq box12112_20_gram417_checked box12112_20_gram422_checked

private def box12112_20_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram415_right.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_20_gram427_run0 : Option (Grid 12) := box12112_20_gram427_run0Rows.map Grid.ofRows
private theorem box12112_20_gram427_run0_eq : (box12112_20_gram415_right.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_20_gram427_run0 := by decide +kernel

private theorem box12112_20_gram427_run : box12112_20_gram415_right.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_20_gram427_run0 :=
  box12112_20_gram427_run0_eq

private def box12112_20_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram427_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram427_left : Option (Grid 12) := box12112_20_gram427_leftRows.map Grid.ofRows
private theorem box12112_20_gram427_left_eq : splitChild? row12112Orientation.signs box12112_20_gram427_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram427_left := by decide +kernel

private def box12112_20_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram427_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram427_right : Option (Grid 12) := box12112_20_gram427_rightRows.map Grid.ofRows
private theorem box12112_20_gram427_right_eq : splitChild? row12112Orientation.signs box12112_20_gram427_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram427_right := by decide +kernel

private def box12112_20_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram427_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032))).map Grid.toRows)
private def box12112_20_gram428_run0 : Option (Grid 12) := box12112_20_gram428_run0Rows.map Grid.ofRows
private theorem box12112_20_gram428_run0_eq : (box12112_20_gram427_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032)) = box12112_20_gram428_run0 := by decide +kernel

private theorem box12112_20_gram428_run : box12112_20_gram427_left.bind (run row12112Orientation.signs 6 0x867372639362863261326032) = box12112_20_gram428_run0 :=
  box12112_20_gram428_run0_eq

private def box12112_20_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram428_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram428_left : Option (Grid 12) := box12112_20_gram428_leftRows.map Grid.ofRows
private theorem box12112_20_gram428_left_eq : splitChild? row12112Orientation.signs box12112_20_gram428_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram428_left := by decide +kernel

private def box12112_20_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram428_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram428_right : Option (Grid 12) := box12112_20_gram428_rightRows.map Grid.ofRows
private theorem box12112_20_gram428_right_eq : splitChild? row12112Orientation.signs box12112_20_gram428_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram428_right := by decide +kernel

private def box12112_20_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram428_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132))).map Grid.toRows)
private def box12112_20_gram429_run0 : Option (Grid 12) := box12112_20_gram429_run0Rows.map Grid.ofRows
private theorem box12112_20_gram429_run0_eq : (box12112_20_gram428_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132)) = box12112_20_gram429_run0 := by decide +kernel

private theorem box12112_20_gram429_run : box12112_20_gram428_left.bind (run row12112Orientation.signs 7 0x8296927192867283918386328132) = box12112_20_gram429_run0 :=
  box12112_20_gram429_run0_eq

def box12112_20_gram429 : Tree 12 := .close 7 0x8296927192867283918386328132
private theorem box12112_20_gram429_checked : box12112_20_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram429_run (by decide +kernel)

private def box12112_20_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram428_right.bind (run row12112Orientation.signs 29 0x86418690849061989086849186909182908290528032927190719031928680639582918286328132927192868673817376327132703272835082))).map Grid.toRows)
private def box12112_20_gram430_run0 : Option (Grid 12) := box12112_20_gram430_run0Rows.map Grid.ofRows
private theorem box12112_20_gram430_run0_eq : (box12112_20_gram428_right.bind (run row12112Orientation.signs 29 0x86418690849061989086849186909182908290528032927190719031928680639582918286328132927192868673817376327132703272835082)) = box12112_20_gram430_run0 := by decide +kernel

private theorem box12112_20_gram430_run : box12112_20_gram428_right.bind (run row12112Orientation.signs 29 0x86418690849061989086849186909182908290528032927190719031928680639582918286328132927192868673817376327132703272835082) = box12112_20_gram430_run0 :=
  box12112_20_gram430_run0_eq

def box12112_20_gram430 : Tree 12 := .close 29 0x86418690849061989086849186909182908290528032927190719031928680639582918286328132927192868673817376327132703272835082
private theorem box12112_20_gram430_checked : box12112_20_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram430_run (by decide +kernel)

def box12112_20_gram428 : Tree 12 := .split 6 0x867372639362863261326032 2 8 (-104582511931713) box12112_20_gram429 box12112_20_gram430
private theorem box12112_20_gram428_checked : box12112_20_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram428_run box12112_20_gram428_left_eq box12112_20_gram428_right_eq box12112_20_gram429_checked box12112_20_gram430_checked

private def box12112_20_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram427_right.bind (run row12112Orientation.signs 4 0x7263936260326130))).map Grid.toRows)
private def box12112_20_gram431_run0 : Option (Grid 12) := box12112_20_gram431_run0Rows.map Grid.ofRows
private theorem box12112_20_gram431_run0_eq : (box12112_20_gram427_right.bind (run row12112Orientation.signs 4 0x7263936260326130)) = box12112_20_gram431_run0 := by decide +kernel

private theorem box12112_20_gram431_run : box12112_20_gram427_right.bind (run row12112Orientation.signs 4 0x7263936260326130) = box12112_20_gram431_run0 :=
  box12112_20_gram431_run0_eq

private def box12112_20_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram431_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram431_left : Option (Grid 12) := box12112_20_gram431_leftRows.map Grid.ofRows
private theorem box12112_20_gram431_left_eq : splitChild? row12112Orientation.signs box12112_20_gram431_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram431_left := by decide +kernel

private def box12112_20_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram431_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram431_right : Option (Grid 12) := box12112_20_gram431_rightRows.map Grid.ofRows
private theorem box12112_20_gram431_right_eq : splitChild? row12112Orientation.signs box12112_20_gram431_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram431_right := by decide +kernel

private def box12112_20_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram431_left.bind (run row12112Orientation.signs 15 0xb162b263b3879071b860b06370639031b387768372839183b86286328132))).map Grid.toRows)
private def box12112_20_gram432_run0 : Option (Grid 12) := box12112_20_gram432_run0Rows.map Grid.ofRows
private theorem box12112_20_gram432_run0_eq : (box12112_20_gram431_left.bind (run row12112Orientation.signs 15 0xb162b263b3879071b860b06370639031b387768372839183b86286328132)) = box12112_20_gram432_run0 := by decide +kernel

private theorem box12112_20_gram432_run : box12112_20_gram431_left.bind (run row12112Orientation.signs 15 0xb162b263b3879071b860b06370639031b387768372839183b86286328132) = box12112_20_gram432_run0 :=
  box12112_20_gram432_run0_eq

private def box12112_20_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram432_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram432_left : Option (Grid 12) := box12112_20_gram432_leftRows.map Grid.ofRows
private theorem box12112_20_gram432_left_eq : splitChild? row12112Orientation.signs box12112_20_gram432_run0 0 0 2 3 (80699157532211) false = box12112_20_gram432_left := by decide +kernel

private def box12112_20_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram432_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram432_right : Option (Grid 12) := box12112_20_gram432_rightRows.map Grid.ofRows
private theorem box12112_20_gram432_right_eq : splitChild? row12112Orientation.signs box12112_20_gram432_run0 0 0 2 3 (80699157532211) true = box12112_20_gram432_right := by decide +kernel

private def box12112_20_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram432_left.bind (run row12112Orientation.signs 32 0xb176b1a5a19476837183b563816351638692a98265825382b372b1728632613292713261a251632161989286b276a19491837632813271325132869072835382936290628652815286326532513260322130))).map Grid.toRows)
private def box12112_20_gram433_run0 : Option (Grid 12) := box12112_20_gram433_run0Rows.map Grid.ofRows
private theorem box12112_20_gram433_run0_eq : (box12112_20_gram432_left.bind (run row12112Orientation.signs 32 0xb176b1a5a19476837183b563816351638692a98265825382b372b1728632613292713261a251632161989286b276a19491837632813271325132869072835382936290628652815286326532513260322130)) = box12112_20_gram433_run0 := by decide +kernel

private def box12112_20_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram433_run0.bind (run row12112Orientation.signs 9 0xb176b1a5a19476837183b563816351638692))).map Grid.toRows)
private def box12112_20_gram433_run32 : Option (Grid 12) := box12112_20_gram433_run32Rows.map Grid.ofRows
private theorem box12112_20_gram433_run32_eq : (box12112_20_gram433_run0.bind (run row12112Orientation.signs 9 0xb176b1a5a19476837183b563816351638692)) = box12112_20_gram433_run32 := by decide +kernel

private theorem box12112_20_gram433_run : box12112_20_gram432_left.bind (run row12112Orientation.signs 41 0xb176b1a5a19476837183b563816351638692a98265825382b372b1728632613292713261a251632161989286b276a19491837632813271325132869072835382936290628652815286326532513260322130) = box12112_20_gram433_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb176b1a5a19476837183b563816351638692a98265825382b372b1728632613292713261a251632161989286b276a19491837632813271325132869072835382936290628652815286326532513260322130 box12112_20_gram433_run0_eq (box12112_20_gram433_run32_eq)

def box12112_20_gram433 : Tree 12 := .close 41 0xb176b1a5a19476837183b563816351638692a98265825382b372b1728632613292713261a251632161989286b276a19491837632813271325132869072835382936290628652815286326532513260322130
private theorem box12112_20_gram433_checked : box12112_20_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram432_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram433_run (by decide +kernel)

private def box12112_20_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram432_right.bind (run row12112Orientation.signs 3 0x829686329271))).map Grid.toRows)
private def box12112_20_gram434_run0 : Option (Grid 12) := box12112_20_gram434_run0Rows.map Grid.ofRows
private theorem box12112_20_gram434_run0_eq : (box12112_20_gram432_right.bind (run row12112Orientation.signs 3 0x829686329271)) = box12112_20_gram434_run0 := by decide +kernel

private theorem box12112_20_gram434_run : box12112_20_gram432_right.bind (run row12112Orientation.signs 3 0x829686329271) = box12112_20_gram434_run0 :=
  box12112_20_gram434_run0_eq

def box12112_20_gram434 : Tree 12 := .close 3 0x829686329271
private theorem box12112_20_gram434_checked : box12112_20_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram434_run (by decide +kernel)

def box12112_20_gram432 : Tree 12 := .split 15 0xb162b263b3879071b860b06370639031b387768372839183b86286328132 2 3 (80699157532211) box12112_20_gram433 box12112_20_gram434
private theorem box12112_20_gram432_checked : box12112_20_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram431_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram432_run box12112_20_gram432_left_eq box12112_20_gram432_right_eq box12112_20_gram433_checked box12112_20_gram434_checked

private def box12112_20_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram431_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b2639286b37676838632b1658673763251327283))).map Grid.toRows)
private def box12112_20_gram435_run0 : Option (Grid 12) := box12112_20_gram435_run0Rows.map Grid.ofRows
private theorem box12112_20_gram435_run0_eq : (box12112_20_gram431_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b2639286b37676838632b1658673763251327283)) = box12112_20_gram435_run0 := by decide +kernel

private theorem box12112_20_gram435_run : box12112_20_gram431_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b2639286b37676838632b1658673763251327283) = box12112_20_gram435_run0 :=
  box12112_20_gram435_run0_eq

private def box12112_20_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram435_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram435_left : Option (Grid 12) := box12112_20_gram435_leftRows.map Grid.ofRows
private theorem box12112_20_gram435_left_eq : splitChild? row12112Orientation.signs box12112_20_gram435_run0 0 0 2 3 (80699157532211) false = box12112_20_gram435_left := by decide +kernel

private def box12112_20_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram435_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram435_right : Option (Grid 12) := box12112_20_gram435_rightRows.map Grid.ofRows
private theorem box12112_20_gram435_right_eq : splitChild? row12112Orientation.signs box12112_20_gram435_run0 0 0 2 3 (80699157532211) true = box12112_20_gram435_right := by decide +kernel

private def box12112_20_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram435_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632653281322130))).map Grid.toRows)
private def box12112_20_gram436_run0 : Option (Grid 12) := box12112_20_gram436_run0Rows.map Grid.ofRows
private theorem box12112_20_gram436_run0_eq : (box12112_20_gram435_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632653281322130)) = box12112_20_gram436_run0 := by decide +kernel

private theorem box12112_20_gram436_run : box12112_20_gram435_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632653281322130) = box12112_20_gram436_run0 :=
  box12112_20_gram436_run0_eq

def box12112_20_gram436 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b2636582538291825182b3728632653281322130
private theorem box12112_20_gram436_checked : box12112_20_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram436_run (by decide +kernel)

private def box12112_20_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram435_right.bind (run row12112Orientation.signs 12 0x805484615461862165216198918251828632813261322130))).map Grid.toRows)
private def box12112_20_gram437_run0 : Option (Grid 12) := box12112_20_gram437_run0Rows.map Grid.ofRows
private theorem box12112_20_gram437_run0_eq : (box12112_20_gram435_right.bind (run row12112Orientation.signs 12 0x805484615461862165216198918251828632813261322130)) = box12112_20_gram437_run0 := by decide +kernel

private theorem box12112_20_gram437_run : box12112_20_gram435_right.bind (run row12112Orientation.signs 12 0x805484615461862165216198918251828632813261322130) = box12112_20_gram437_run0 :=
  box12112_20_gram437_run0_eq

def box12112_20_gram437 : Tree 12 := .close 12 0x805484615461862165216198918251828632813261322130
private theorem box12112_20_gram437_checked : box12112_20_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram437_run (by decide +kernel)

def box12112_20_gram435 : Tree 12 := .split 14 0xb263b372b263b372b2639286b37676838632b1658673763251327283 2 3 (80699157532211) box12112_20_gram436 box12112_20_gram437
private theorem box12112_20_gram435_checked : box12112_20_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram435_run box12112_20_gram435_left_eq box12112_20_gram435_right_eq box12112_20_gram436_checked box12112_20_gram437_checked

def box12112_20_gram431 : Tree 12 := .split 4 0x7263936260326130 2 8 (-104582511931713) box12112_20_gram432 box12112_20_gram435
private theorem box12112_20_gram431_checked : box12112_20_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram427_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram431_run box12112_20_gram431_left_eq box12112_20_gram431_right_eq box12112_20_gram432_checked box12112_20_gram435_checked

def box12112_20_gram427 : Tree 12 := .split 3 0x927172832130 3 6 (-18052787215374) box12112_20_gram428 box12112_20_gram431
private theorem box12112_20_gram427_checked : box12112_20_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram427_run box12112_20_gram427_left_eq box12112_20_gram427_right_eq box12112_20_gram428_checked box12112_20_gram431_checked

def box12112_20_gram415 : Tree 12 := .split 1 0x5120 2 3 (72657237722502) box12112_20_gram416 box12112_20_gram427
private theorem box12112_20_gram415_checked : box12112_20_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram414_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram415_run box12112_20_gram415_left_eq box12112_20_gram415_right_eq box12112_20_gram416_checked box12112_20_gram427_checked

private def box12112_20_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram414_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_20_gram438_run0 : Option (Grid 12) := box12112_20_gram438_run0Rows.map Grid.ofRows
private theorem box12112_20_gram438_run0_eq : (box12112_20_gram414_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_20_gram438_run0 := by decide +kernel

private theorem box12112_20_gram438_run : box12112_20_gram414_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_20_gram438_run0 :=
  box12112_20_gram438_run0_eq

private def box12112_20_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram438_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram438_left : Option (Grid 12) := box12112_20_gram438_leftRows.map Grid.ofRows
private theorem box12112_20_gram438_left_eq : splitChild? row12112Orientation.signs box12112_20_gram438_run0 0 0 2 3 (72657237722502) false = box12112_20_gram438_left := by decide +kernel

private def box12112_20_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram438_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram438_right : Option (Grid 12) := box12112_20_gram438_rightRows.map Grid.ofRows
private theorem box12112_20_gram438_right_eq : splitChild? row12112Orientation.signs box12112_20_gram438_run0 0 0 2 3 (72657237722502) true = box12112_20_gram438_right := by decide +kernel

private def box12112_20_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram438_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582538291825182928686b382b3b873b263b132b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b16576838632728386526532813251322130))).map Grid.toRows)
private def box12112_20_gram439_run0 : Option (Grid 12) := box12112_20_gram439_run0Rows.map Grid.ofRows
private theorem box12112_20_gram439_run0_eq : (box12112_20_gram438_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5636582538291825182928686b382b3b873b263b132b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b16576838632728386526532813251322130)) = box12112_20_gram439_run0 := by decide +kernel

private def box12112_20_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram439_run0.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182928686b3))).map Grid.toRows)
private def box12112_20_gram439_run32 : Option (Grid 12) := box12112_20_gram439_run32Rows.map Grid.ofRows
private theorem box12112_20_gram439_run32_eq : (box12112_20_gram439_run0.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182928686b3)) = box12112_20_gram439_run32 := by decide +kernel

private theorem box12112_20_gram439_run : box12112_20_gram438_left.bind (run row12112Orientation.signs 41 0xb1a5a194b5636582538291825182928686b382b3b873b263b132b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b16576838632728386526532813251322130) = box12112_20_gram439_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a5a194b5636582538291825182928686b382b3b873b263b132b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b16576838632728386526532813251322130 box12112_20_gram439_run0_eq (box12112_20_gram439_run32_eq)

def box12112_20_gram439 : Tree 12 := .close 41 0xb1a5a194b5636582538291825182928686b382b3b873b263b132b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b276b16576838632728386526532813251322130
private theorem box12112_20_gram439_checked : box12112_20_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram438_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram439_run (by decide +kernel)

private def box12112_20_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram438_right.bind (run row12112Orientation.signs 7 0x86524210b1657283613251322130))).map Grid.toRows)
private def box12112_20_gram440_run0 : Option (Grid 12) := box12112_20_gram440_run0Rows.map Grid.ofRows
private theorem box12112_20_gram440_run0_eq : (box12112_20_gram438_right.bind (run row12112Orientation.signs 7 0x86524210b1657283613251322130)) = box12112_20_gram440_run0 := by decide +kernel

private theorem box12112_20_gram440_run : box12112_20_gram438_right.bind (run row12112Orientation.signs 7 0x86524210b1657283613251322130) = box12112_20_gram440_run0 :=
  box12112_20_gram440_run0_eq

private def box12112_20_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram440_run0 0 0 3 6 (-18052787215374) false).map Grid.toRows)
private def box12112_20_gram440_left : Option (Grid 12) := box12112_20_gram440_leftRows.map Grid.ofRows
private theorem box12112_20_gram440_left_eq : splitChild? row12112Orientation.signs box12112_20_gram440_run0 0 0 3 6 (-18052787215374) false = box12112_20_gram440_left := by decide +kernel

private def box12112_20_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram440_run0 0 0 3 6 (-18052787215374) true).map Grid.toRows)
private def box12112_20_gram440_right : Option (Grid 12) := box12112_20_gram440_rightRows.map Grid.ofRows
private theorem box12112_20_gram440_right_eq : splitChild? row12112Orientation.signs box12112_20_gram440_run0 0 0 3 6 (-18052787215374) true = box12112_20_gram440_right := by decide +kernel

private def box12112_20_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram440_left.bind (run row12112Orientation.signs 3 0xb27676838632))).map Grid.toRows)
private def box12112_20_gram441_run0 : Option (Grid 12) := box12112_20_gram441_run0Rows.map Grid.ofRows
private theorem box12112_20_gram441_run0_eq : (box12112_20_gram440_left.bind (run row12112Orientation.signs 3 0xb27676838632)) = box12112_20_gram441_run0 := by decide +kernel

private theorem box12112_20_gram441_run : box12112_20_gram440_left.bind (run row12112Orientation.signs 3 0xb27676838632) = box12112_20_gram441_run0 :=
  box12112_20_gram441_run0_eq

private def box12112_20_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram441_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram441_left : Option (Grid 12) := box12112_20_gram441_leftRows.map Grid.ofRows
private theorem box12112_20_gram441_left_eq : splitChild? row12112Orientation.signs box12112_20_gram441_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram441_left := by decide +kernel

private def box12112_20_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram441_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram441_right : Option (Grid 12) := box12112_20_gram441_rightRows.map Grid.ofRows
private theorem box12112_20_gram441_right_eq : splitChild? row12112Orientation.signs box12112_20_gram441_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram441_right := by decide +kernel

private def box12112_20_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram441_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3729286a194728365829182518286328132))).map Grid.toRows)
private def box12112_20_gram442_run0 : Option (Grid 12) := box12112_20_gram442_run0Rows.map Grid.ofRows
private theorem box12112_20_gram442_run0_eq : (box12112_20_gram441_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3729286a194728365829182518286328132)) = box12112_20_gram442_run0 := by decide +kernel

private theorem box12112_20_gram442_run : box12112_20_gram441_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b3729286a194728365829182518286328132) = box12112_20_gram442_run0 :=
  box12112_20_gram442_run0_eq

private def box12112_20_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram442_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram442_left : Option (Grid 12) := box12112_20_gram442_leftRows.map Grid.ofRows
private theorem box12112_20_gram442_left_eq : splitChild? row12112Orientation.signs box12112_20_gram442_run0 0 0 2 3 (80699157532211) false = box12112_20_gram442_left := by decide +kernel

private def box12112_20_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram442_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram442_right : Option (Grid 12) := box12112_20_gram442_rightRows.map Grid.ofRows
private theorem box12112_20_gram442_right_eq : splitChild? row12112Orientation.signs box12112_20_gram442_run0 0 0 2 3 (80699157532211) true = box12112_20_gram442_right := by decide +kernel

private def box12112_20_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram442_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132))).map Grid.toRows)
private def box12112_20_gram443_run0 : Option (Grid 12) := box12112_20_gram443_run0Rows.map Grid.ofRows
private theorem box12112_20_gram443_run0_eq : (box12112_20_gram442_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132)) = box12112_20_gram443_run0 := by decide +kernel

private theorem box12112_20_gram443_run : box12112_20_gram442_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132) = box12112_20_gram443_run0 :=
  box12112_20_gram443_run0_eq

def box12112_20_gram443 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132
private theorem box12112_20_gram443_checked : box12112_20_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram443_run (by decide +kernel)

private def box12112_20_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram442_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563a982538291825182b372b1726532813251329271a2512130))).map Grid.toRows)
private def box12112_20_gram444_run0 : Option (Grid 12) := box12112_20_gram444_run0Rows.map Grid.ofRows
private theorem box12112_20_gram444_run0_eq : (box12112_20_gram442_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563a982538291825182b372b1726532813251329271a2512130)) = box12112_20_gram444_run0 := by decide +kernel

private theorem box12112_20_gram444_run : box12112_20_gram442_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a19472837183b563a982538291825182b372b1726532813251329271a2512130) = box12112_20_gram444_run0 :=
  box12112_20_gram444_run0_eq

def box12112_20_gram444 : Tree 12 := .close 21 0xb372b36272b1b271b1a5a19472837183b563a982538291825182b372b1726532813251329271a2512130
private theorem box12112_20_gram444_checked : box12112_20_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram444_run (by decide +kernel)

def box12112_20_gram442 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b3729286a194728365829182518286328132 2 3 (80699157532211) box12112_20_gram443 box12112_20_gram444
private theorem box12112_20_gram442_checked : box12112_20_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram441_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram442_run box12112_20_gram442_left_eq box12112_20_gram442_right_eq box12112_20_gram443_checked box12112_20_gram444_checked

private def box12112_20_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram441_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_20_gram445_run0 : Option (Grid 12) := box12112_20_gram445_run0Rows.map Grid.ofRows
private theorem box12112_20_gram445_run0_eq : (box12112_20_gram441_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_20_gram445_run0 := by decide +kernel

private theorem box12112_20_gram445_run : box12112_20_gram441_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_20_gram445_run0 :=
  box12112_20_gram445_run0_eq

def box12112_20_gram445 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_20_gram445_checked : box12112_20_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram445_run (by decide +kernel)

def box12112_20_gram441 : Tree 12 := .split 3 0xb27676838632 2 8 (-81674856769581) box12112_20_gram442 box12112_20_gram445
private theorem box12112_20_gram441_checked : box12112_20_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram440_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram441_run box12112_20_gram441_left_eq box12112_20_gram441_right_eq box12112_20_gram442_checked box12112_20_gram445_checked

private def box12112_20_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram440_right.bind (run row12112Orientation.signs 3 0xb27676837632))).map Grid.toRows)
private def box12112_20_gram446_run0 : Option (Grid 12) := box12112_20_gram446_run0Rows.map Grid.ofRows
private theorem box12112_20_gram446_run0_eq : (box12112_20_gram440_right.bind (run row12112Orientation.signs 3 0xb27676837632)) = box12112_20_gram446_run0 := by decide +kernel

private theorem box12112_20_gram446_run : box12112_20_gram440_right.bind (run row12112Orientation.signs 3 0xb27676837632) = box12112_20_gram446_run0 :=
  box12112_20_gram446_run0_eq

private def box12112_20_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram446_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram446_left : Option (Grid 12) := box12112_20_gram446_leftRows.map Grid.ofRows
private theorem box12112_20_gram446_left_eq : splitChild? row12112Orientation.signs box12112_20_gram446_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram446_left := by decide +kernel

private def box12112_20_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram446_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram446_right : Option (Grid 12) := box12112_20_gram446_rightRows.map Grid.ofRows
private theorem box12112_20_gram446_right_eq : splitChild? row12112Orientation.signs box12112_20_gram446_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram446_right := by decide +kernel

private def box12112_20_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram446_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372928672838632))).map Grid.toRows)
private def box12112_20_gram447_run0 : Option (Grid 12) := box12112_20_gram447_run0Rows.map Grid.ofRows
private theorem box12112_20_gram447_run0_eq : (box12112_20_gram446_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372928672838632)) = box12112_20_gram447_run0 := by decide +kernel

private theorem box12112_20_gram447_run : box12112_20_gram446_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372928672838632) = box12112_20_gram447_run0 :=
  box12112_20_gram447_run0_eq

private def box12112_20_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram447_run0 0 0 2 3 (80699157532211) false).map Grid.toRows)
private def box12112_20_gram447_left : Option (Grid 12) := box12112_20_gram447_leftRows.map Grid.ofRows
private theorem box12112_20_gram447_left_eq : splitChild? row12112Orientation.signs box12112_20_gram447_run0 0 0 2 3 (80699157532211) false = box12112_20_gram447_left := by decide +kernel

private def box12112_20_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram447_run0 0 0 2 3 (80699157532211) true).map Grid.toRows)
private def box12112_20_gram447_right : Option (Grid 12) := box12112_20_gram447_rightRows.map Grid.ofRows
private theorem box12112_20_gram447_right_eq : splitChild? row12112Orientation.signs box12112_20_gram447_run0 0 0 2 3 (80699157532211) true = box12112_20_gram447_right := by decide +kernel

private def box12112_20_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram447_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132))).map Grid.toRows)
private def box12112_20_gram448_run0 : Option (Grid 12) := box12112_20_gram448_run0Rows.map Grid.ofRows
private theorem box12112_20_gram448_run0_eq : (box12112_20_gram447_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132)) = box12112_20_gram448_run0 := by decide +kernel

private theorem box12112_20_gram448_run : box12112_20_gram447_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132) = box12112_20_gram448_run0 :=
  box12112_20_gram448_run0_eq

def box12112_20_gram448 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863265328132
private theorem box12112_20_gram448_checked : box12112_20_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram448_run (by decide +kernel)

private def box12112_20_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram447_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_20_gram449_run0 : Option (Grid 12) := box12112_20_gram449_run0Rows.map Grid.ofRows
private theorem box12112_20_gram449_run0_eq : (box12112_20_gram447_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3726532813251322130)) = box12112_20_gram449_run0 := by decide +kernel

private theorem box12112_20_gram449_run : box12112_20_gram447_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b2636582538291825182b3726532813251322130) = box12112_20_gram449_run0 :=
  box12112_20_gram449_run0_eq

def box12112_20_gram449 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b2636582538291825182b3726532813251322130
private theorem box12112_20_gram449_checked : box12112_20_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram449_run (by decide +kernel)

def box12112_20_gram447 : Tree 12 := .split 9 0xb263b372b263b372b263b372928672838632 2 3 (80699157532211) box12112_20_gram448 box12112_20_gram449
private theorem box12112_20_gram447_checked : box12112_20_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram447_run box12112_20_gram447_left_eq box12112_20_gram447_right_eq box12112_20_gram448_checked box12112_20_gram449_checked

private def box12112_20_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram446_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_20_gram450_run0 : Option (Grid 12) := box12112_20_gram450_run0Rows.map Grid.ofRows
private theorem box12112_20_gram450_run0_eq : (box12112_20_gram446_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_20_gram450_run0 := by decide +kernel

private theorem box12112_20_gram450_run : box12112_20_gram446_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_20_gram450_run0 :=
  box12112_20_gram450_run0_eq

def box12112_20_gram450 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_20_gram450_checked : box12112_20_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram450_run (by decide +kernel)

def box12112_20_gram446 : Tree 12 := .split 3 0xb27676837632 2 8 (-81674856769581) box12112_20_gram447 box12112_20_gram450
private theorem box12112_20_gram446_checked : box12112_20_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram440_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram446_run box12112_20_gram446_left_eq box12112_20_gram446_right_eq box12112_20_gram447_checked box12112_20_gram450_checked

def box12112_20_gram440 : Tree 12 := .split 7 0x86524210b1657283613251322130 3 6 (-18052787215374) box12112_20_gram441 box12112_20_gram446
private theorem box12112_20_gram440_checked : box12112_20_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram440_run box12112_20_gram440_left_eq box12112_20_gram440_right_eq box12112_20_gram441_checked box12112_20_gram446_checked

def box12112_20_gram438 : Tree 12 := .split 1 0x5120 2 3 (72657237722502) box12112_20_gram439 box12112_20_gram440
private theorem box12112_20_gram438_checked : box12112_20_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram414_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram438_run box12112_20_gram438_left_eq box12112_20_gram438_right_eq box12112_20_gram439_checked box12112_20_gram440_checked

def box12112_20_gram414 : Tree 12 := .split 4 0xb263726350636532 2 8 (-93128684350647) box12112_20_gram415 box12112_20_gram438
theorem box12112_20_gram414_checked : box12112_20_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram413_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram414_run box12112_20_gram414_left_eq box12112_20_gram414_right_eq box12112_20_gram415_checked box12112_20_gram438_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
