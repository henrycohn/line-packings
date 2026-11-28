module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram214_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532))).map Grid.toRows)
private def box12112_28_gram215_run0 : Option (Grid 12) := box12112_28_gram215_run0Rows.map Grid.ofRows
private theorem box12112_28_gram215_run0_eq : (box12112_28_gram214_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532)) = box12112_28_gram215_run0 := by decide +kernel

private theorem box12112_28_gram215_run : box12112_28_gram214_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532) = box12112_28_gram215_run0 :=
  box12112_28_gram215_run0_eq

private def box12112_28_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram215_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram215_left : Option (Grid 12) := box12112_28_gram215_leftRows.map Grid.ofRows
private theorem box12112_28_gram215_left_eq : splitChild? row12112Orientation.signs box12112_28_gram215_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram215_left := by decide +kernel

private def box12112_28_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram215_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram215_right : Option (Grid 12) := box12112_28_gram215_rightRows.map Grid.ofRows
private theorem box12112_28_gram215_right_eq : splitChild? row12112Orientation.signs box12112_28_gram215_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram215_right := by decide +kernel

private theorem box12112_28_gram216_run : box12112_28_gram215_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram215_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram215_left

private def box12112_28_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram215_left 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram216_left : Option (Grid 12) := box12112_28_gram216_leftRows.map Grid.ofRows
private theorem box12112_28_gram216_left_eq : splitChild? row12112Orientation.signs box12112_28_gram215_left 0 0 2 8 (-152780222060812) false = box12112_28_gram216_left := by decide +kernel

private def box12112_28_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram215_left 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram216_right : Option (Grid 12) := box12112_28_gram216_rightRows.map Grid.ofRows
private theorem box12112_28_gram216_right_eq : splitChild? row12112Orientation.signs box12112_28_gram215_left 0 0 2 8 (-152780222060812) true = box12112_28_gram216_right := by decide +kernel

private def box12112_28_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram216_left.bind (run row12112Orientation.signs 2 0x72857283))).map Grid.toRows)
private def box12112_28_gram217_run0 : Option (Grid 12) := box12112_28_gram217_run0Rows.map Grid.ofRows
private theorem box12112_28_gram217_run0_eq : (box12112_28_gram216_left.bind (run row12112Orientation.signs 2 0x72857283)) = box12112_28_gram217_run0 := by decide +kernel

private theorem box12112_28_gram217_run : box12112_28_gram216_left.bind (run row12112Orientation.signs 2 0x72857283) = box12112_28_gram217_run0 :=
  box12112_28_gram217_run0_eq

private def box12112_28_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram217_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram217_left : Option (Grid 12) := box12112_28_gram217_leftRows.map Grid.ofRows
private theorem box12112_28_gram217_left_eq : splitChild? row12112Orientation.signs box12112_28_gram217_run0 0 0 2 3 (34898502095956) false = box12112_28_gram217_left := by decide +kernel

private def box12112_28_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram217_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram217_right : Option (Grid 12) := box12112_28_gram217_rightRows.map Grid.ofRows
private theorem box12112_28_gram217_right_eq : splitChild? row12112Orientation.signs box12112_28_gram217_run0 0 0 2 3 (34898502095956) true = box12112_28_gram217_right := by decide +kernel

private def box12112_28_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram217_left.bind (run row12112Orientation.signs 6 0x728386528632653271322130))).map Grid.toRows)
private def box12112_28_gram218_run0 : Option (Grid 12) := box12112_28_gram218_run0Rows.map Grid.ofRows
private theorem box12112_28_gram218_run0_eq : (box12112_28_gram217_left.bind (run row12112Orientation.signs 6 0x728386528632653271322130)) = box12112_28_gram218_run0 := by decide +kernel

private theorem box12112_28_gram218_run : box12112_28_gram217_left.bind (run row12112Orientation.signs 6 0x728386528632653271322130) = box12112_28_gram218_run0 :=
  box12112_28_gram218_run0_eq

private def box12112_28_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram218_run0 0 0 3 6 (-20210692644388) false).map Grid.toRows)
private def box12112_28_gram218_left : Option (Grid 12) := box12112_28_gram218_leftRows.map Grid.ofRows
private theorem box12112_28_gram218_left_eq : splitChild? row12112Orientation.signs box12112_28_gram218_run0 0 0 3 6 (-20210692644388) false = box12112_28_gram218_left := by decide +kernel

private def box12112_28_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram218_run0 0 0 3 6 (-20210692644388) true).map Grid.toRows)
private def box12112_28_gram218_right : Option (Grid 12) := box12112_28_gram218_rightRows.map Grid.ofRows
private theorem box12112_28_gram218_right_eq : splitChild? row12112Orientation.signs box12112_28_gram218_run0 0 0 3 6 (-20210692644388) true = box12112_28_gram218_right := by decide +kernel

private def box12112_28_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram218_left.bind (run row12112Orientation.signs 6 0x928690625062763261326032))).map Grid.toRows)
private def box12112_28_gram219_run0 : Option (Grid 12) := box12112_28_gram219_run0Rows.map Grid.ofRows
private theorem box12112_28_gram219_run0_eq : (box12112_28_gram218_left.bind (run row12112Orientation.signs 6 0x928690625062763261326032)) = box12112_28_gram219_run0 := by decide +kernel

private theorem box12112_28_gram219_run : box12112_28_gram218_left.bind (run row12112Orientation.signs 6 0x928690625062763261326032) = box12112_28_gram219_run0 :=
  box12112_28_gram219_run0_eq

private def box12112_28_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram219_run0 0 0 2 8 (-158416670233635) false).map Grid.toRows)
private def box12112_28_gram219_left : Option (Grid 12) := box12112_28_gram219_leftRows.map Grid.ofRows
private theorem box12112_28_gram219_left_eq : splitChild? row12112Orientation.signs box12112_28_gram219_run0 0 0 2 8 (-158416670233635) false = box12112_28_gram219_left := by decide +kernel

private def box12112_28_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram219_run0 0 0 2 8 (-158416670233635) true).map Grid.toRows)
private def box12112_28_gram219_right : Option (Grid 12) := box12112_28_gram219_rightRows.map Grid.ofRows
private theorem box12112_28_gram219_right_eq : splitChild? row12112Orientation.signs box12112_28_gram219_run0 0 0 2 8 (-158416670233635) true = box12112_28_gram219_right := by decide +kernel

private def box12112_28_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram219_left.bind (run row12112Orientation.signs 32 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a72161979783816391726197b376936597839582a17271327032927172859365a19495829172763275326532713292719286a2857285768375837283756353825082865286328032))).map Grid.toRows)
private def box12112_28_gram220_run0 : Option (Grid 12) := box12112_28_gram220_run0Rows.map Grid.ofRows
private theorem box12112_28_gram220_run0_eq : (box12112_28_gram219_left.bind (run row12112Orientation.signs 32 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a72161979783816391726197b376936597839582a17271327032927172859365a19495829172763275326532713292719286a2857285768375837283756353825082865286328032)) = box12112_28_gram220_run0 := by decide +kernel

private def box12112_28_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram220_run0.bind (run row12112Orientation.signs 32 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a721619797838163))).map Grid.toRows)
private def box12112_28_gram220_run32 : Option (Grid 12) := box12112_28_gram220_run32Rows.map Grid.ofRows
private theorem box12112_28_gram220_run32_eq : (box12112_28_gram220_run0.bind (run row12112Orientation.signs 32 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a721619797838163)) = box12112_28_gram220_run32 := by decide +kernel

private def box12112_28_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram220_run32.bind (run row12112Orientation.signs 24 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a3214321))).map Grid.toRows)
private def box12112_28_gram220_run64 : Option (Grid 12) := box12112_28_gram220_run64Rows.map Grid.ofRows
private theorem box12112_28_gram220_run64_eq : (box12112_28_gram220_run32.bind (run row12112Orientation.signs 24 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a3214321)) = box12112_28_gram220_run64 := by decide +kernel

private theorem box12112_28_gram220_run : box12112_28_gram219_left.bind (run row12112Orientation.signs 88 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a72161979783816391726197b376936597839582a17271327032927172859365a19495829172763275326532713292719286a2857285768375837283756353825082865286328032) = box12112_28_gram220_run64 :=
  run_from_eq row12112Orientation.signs 32 56 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a72161979783816391726197b376936597839582a17271327032927172859365a19495829172763275326532713292719286a2857285768375837283756353825082865286328032 box12112_28_gram220_run0_eq (run_from_eq row12112Orientation.signs 32 24 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a721619797838163 box12112_28_gram220_run32_eq (box12112_28_gram220_run64_eq))

def box12112_28_gram220 : Tree 12 := .close 88 0x32a5a365a36464a3a263a653a643a3724372a342a63264324271a321432174ba4263a253b43264324231a721a32143214398a3b7a194a9844263a253b372a341432184904398a3b74296648140818490408190714031439893659065b26381639582849143919271a72161979783816391726197b376936597839582a17271327032927172859365a19495829172763275326532713292719286a2857285768375837283756353825082865286328032
private theorem box12112_28_gram220_checked : box12112_28_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram220_run (by decide +kernel)

private def box12112_28_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram219_right.bind (run row12112Orientation.signs 32 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5b563b263b163b063b872b37284919071a051a721a194b863b263b372917265328132703292869086b276a2859065768372838163516395825382508286328032))).map Grid.toRows)
private def box12112_28_gram221_run0 : Option (Grid 12) := box12112_28_gram221_run0Rows.map Grid.ofRows
private theorem box12112_28_gram221_run0_eq : (box12112_28_gram219_right.bind (run row12112Orientation.signs 32 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5b563b263b163b063b872b37284919071a051a721a194b863b263b372917265328132703292869086b276a2859065768372838163516395825382508286328032)) = box12112_28_gram221_run0 := by decide +kernel

private def box12112_28_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram221_run0.bind (run row12112Orientation.signs 28 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5))).map Grid.toRows)
private def box12112_28_gram221_run32 : Option (Grid 12) := box12112_28_gram221_run32Rows.map Grid.ofRows
private theorem box12112_28_gram221_run32_eq : (box12112_28_gram221_run0.bind (run row12112Orientation.signs 28 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5)) = box12112_28_gram221_run32 := by decide +kernel

private theorem box12112_28_gram221_run : box12112_28_gram219_right.bind (run row12112Orientation.signs 60 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5b563b263b163b063b872b37284919071a051a721a194b863b263b372917265328132703292869086b276a2859065768372838163516395825382508286328032) = box12112_28_gram221_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5b563b263b163b063b872b37284919071a051a721a194b863b263b372917265328132703292869086b276a2859065768372838163516395825382508286328032 box12112_28_gram221_run0_eq (box12112_28_gram221_run32_eq)

def box12112_28_gram221 : Tree 12 := .close 60 0xb1a4a164a6b3a653b132b4816481a3218490a150b430a310431051baa0b8a3b7a8b5b1a5b563b063b872b372b1324081a150a0b8a0b7a8b5b563b263b163b063b872b37284919071a051a721a194b863b263b372917265328132703292869086b276a2859065768372838163516395825382508286328032
private theorem box12112_28_gram221_checked : box12112_28_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram221_run (by decide +kernel)

def box12112_28_gram219 : Tree 12 := .split 6 0x928690625062763261326032 2 8 (-158416670233635) box12112_28_gram220 box12112_28_gram221
private theorem box12112_28_gram219_checked : box12112_28_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram219_run box12112_28_gram219_left_eq box12112_28_gram219_right_eq box12112_28_gram220_checked box12112_28_gram221_checked

private def box12112_28_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram218_right.bind (run row12112Orientation.signs 32 0xa285b863b263b372b263b372b263b163b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271a194b2637132b376728575639172a05276329286728576837563506286527632653261326032))).map Grid.toRows)
private def box12112_28_gram222_run0 : Option (Grid 12) := box12112_28_gram222_run0Rows.map Grid.ofRows
private theorem box12112_28_gram222_run0_eq : (box12112_28_gram218_right.bind (run row12112Orientation.signs 32 0xa285b863b263b372b263b372b263b163b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271a194b2637132b376728575639172a05276329286728576837563506286527632653261326032)) = box12112_28_gram222_run0 := by decide +kernel

private def box12112_28_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram222_run0.bind (run row12112Orientation.signs 11 0xa285b863b263b372b263b372b263b163b372b263b372))).map Grid.toRows)
private def box12112_28_gram222_run32 : Option (Grid 12) := box12112_28_gram222_run32Rows.map Grid.ofRows
private theorem box12112_28_gram222_run32_eq : (box12112_28_gram222_run0.bind (run row12112Orientation.signs 11 0xa285b863b263b372b263b372b263b163b372b263b372)) = box12112_28_gram222_run32 := by decide +kernel

private theorem box12112_28_gram222_run : box12112_28_gram218_right.bind (run row12112Orientation.signs 43 0xa285b863b263b372b263b372b263b163b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271a194b2637132b376728575639172a05276329286728576837563506286527632653261326032) = box12112_28_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xa285b863b263b372b263b372b263b163b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271a194b2637132b376728575639172a05276329286728576837563506286527632653261326032 box12112_28_gram222_run0_eq (box12112_28_gram222_run32_eq)

private def box12112_28_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram222_run32 0 0 2 8 (-158416670233635) false).map Grid.toRows)
private def box12112_28_gram222_left : Option (Grid 12) := box12112_28_gram222_leftRows.map Grid.ofRows
private theorem box12112_28_gram222_left_eq : splitChild? row12112Orientation.signs box12112_28_gram222_run32 0 0 2 8 (-158416670233635) false = box12112_28_gram222_left := by decide +kernel

private def box12112_28_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram222_run32 0 0 2 8 (-158416670233635) true).map Grid.toRows)
private def box12112_28_gram222_right : Option (Grid 12) := box12112_28_gram222_rightRows.map Grid.ofRows
private theorem box12112_28_gram222_right_eq : splitChild? row12112Orientation.signs box12112_28_gram222_run32 0 0 2 8 (-158416670233635) true = box12112_28_gram222_right := by decide +kernel

private def box12112_28_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram222_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8a8b572859365a194b5637563b2635163b0639582b872b372917276326532b1327132a05192867285a194758372839183b2638163516353825082b37286328032))).map Grid.toRows)
private def box12112_28_gram223_run0 : Option (Grid 12) := box12112_28_gram223_run0Rows.map Grid.ofRows
private theorem box12112_28_gram223_run0_eq : (box12112_28_gram222_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8a8b572859365a194b5637563b2635163b0639582b872b372917276326532b1327132a05192867285a194758372839183b2638163516353825082b37286328032)) = box12112_28_gram223_run0 := by decide +kernel

private def box12112_28_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram223_run0.bind (run row12112Orientation.signs 31 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8))).map Grid.toRows)
private def box12112_28_gram223_run32 : Option (Grid 12) := box12112_28_gram223_run32Rows.map Grid.ofRows
private theorem box12112_28_gram223_run32_eq : (box12112_28_gram223_run0.bind (run row12112Orientation.signs 31 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8)) = box12112_28_gram223_run32 := by decide +kernel

private theorem box12112_28_gram223_run : box12112_28_gram222_left.bind (run row12112Orientation.signs 63 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8a8b572859365a194b5637563b2635163b0639582b872b372917276326532b1327132a05192867285a194758372839183b2638163516353825082b37286328032) = box12112_28_gram223_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8a8b572859365a194b5637563b2635163b0639582b872b372917276326532b1327132a05192867285a194758372839183b2638163516353825082b37286328032 box12112_28_gram223_run0_eq (box12112_28_gram223_run32_eq)

def box12112_28_gram223 : Tree 12 := .close 63 0xb1a5a194b5a3b563b372a3729172b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a1949783b563b263b063b872b372a051a941a721a150a0b8a8b572859365a194b5637563b2635163b0639582b872b372917276326532b1327132a05192867285a194758372839183b2638163516353825082b37286328032
private theorem box12112_28_gram223_checked : box12112_28_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram223_run (by decide +kernel)

private def box12112_28_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram222_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b372917250626532b1327132a05192867283b263516353825082b37286328032))).map Grid.toRows)
private def box12112_28_gram224_run0 : Option (Grid 12) := box12112_28_gram224_run0Rows.map Grid.ofRows
private theorem box12112_28_gram224_run0_eq : (box12112_28_gram222_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b372917250626532b1327132a05192867283b263516353825082b37286328032)) = box12112_28_gram224_run0 := by decide +kernel

private def box12112_28_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram224_run0.bind (run row12112Orientation.signs 4 0x51baa1b7b1a5a194))).map Grid.toRows)
private def box12112_28_gram224_run32 : Option (Grid 12) := box12112_28_gram224_run32Rows.map Grid.ofRows
private theorem box12112_28_gram224_run32_eq : (box12112_28_gram224_run0.bind (run row12112Orientation.signs 4 0x51baa1b7b1a5a194)) = box12112_28_gram224_run32 := by decide +kernel

private theorem box12112_28_gram224_run : box12112_28_gram222_right.bind (run row12112Orientation.signs 36 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b372917250626532b1327132a05192867283b263516353825082b37286328032) = box12112_28_gram224_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b372917250626532b1327132a05192867283b263516353825082b37286328032 box12112_28_gram224_run0_eq (box12112_28_gram224_run32_eq)

def box12112_28_gram224 : Tree 12 := .close 36 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b372917250626532b1327132a05192867283b263516353825082b37286328032
private theorem box12112_28_gram224_checked : box12112_28_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram224_run (by decide +kernel)

def box12112_28_gram222 : Tree 12 := .split 43 0xa285b863b263b372b263b372b263b163b372b263b372b263b372b263b372b263b372b263b3729365b2639582b3729271a194b2637132b376728575639172a05276329286728576837563506286527632653261326032 2 8 (-158416670233635) box12112_28_gram223 box12112_28_gram224
private theorem box12112_28_gram222_checked : box12112_28_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram222_run box12112_28_gram222_left_eq box12112_28_gram222_right_eq box12112_28_gram223_checked box12112_28_gram224_checked

def box12112_28_gram218 : Tree 12 := .split 6 0x728386528632653271322130 3 6 (-20210692644388) box12112_28_gram219 box12112_28_gram222
private theorem box12112_28_gram218_checked : box12112_28_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram218_run box12112_28_gram218_left_eq box12112_28_gram218_right_eq box12112_28_gram219_checked box12112_28_gram222_checked

private def box12112_28_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram217_right.bind (run row12112Orientation.signs 32 0x61946481869084908691408190716197819691839362906276327132703284919271619781969286728576837283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_28_gram225_run0 : Option (Grid 12) := box12112_28_gram225_run0Rows.map Grid.ofRows
private theorem box12112_28_gram225_run0_eq : (box12112_28_gram217_right.bind (run row12112Orientation.signs 32 0x61946481869084908691408190716197819691839362906276327132703284919271619781969286728576837283918393628652815286327532653281327132613251328032603292712130)) = box12112_28_gram225_run0 := by decide +kernel

private def box12112_28_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram225_run0.bind (run row12112Orientation.signs 6 0x619464818690849086914081))).map Grid.toRows)
private def box12112_28_gram225_run32 : Option (Grid 12) := box12112_28_gram225_run32Rows.map Grid.ofRows
private theorem box12112_28_gram225_run32_eq : (box12112_28_gram225_run0.bind (run row12112Orientation.signs 6 0x619464818690849086914081)) = box12112_28_gram225_run32 := by decide +kernel

private theorem box12112_28_gram225_run : box12112_28_gram217_right.bind (run row12112Orientation.signs 38 0x61946481869084908691408190716197819691839362906276327132703284919271619781969286728576837283918393628652815286327532653281327132613251328032603292712130) = box12112_28_gram225_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946481869084908691408190716197819691839362906276327132703284919271619781969286728576837283918393628652815286327532653281327132613251328032603292712130 box12112_28_gram225_run0_eq (box12112_28_gram225_run32_eq)

def box12112_28_gram225 : Tree 12 := .close 38 0x61946481869084908691408190716197819691839362906276327132703284919271619781969286728576837283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_28_gram225_checked : box12112_28_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram225_run (by decide +kernel)

def box12112_28_gram217 : Tree 12 := .split 2 0x72857283 2 3 (34898502095956) box12112_28_gram218 box12112_28_gram225
private theorem box12112_28_gram217_checked : box12112_28_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram217_run box12112_28_gram217_left_eq box12112_28_gram217_right_eq box12112_28_gram218_checked box12112_28_gram225_checked

private def box12112_28_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram216_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_28_gram226_run0 : Option (Grid 12) := box12112_28_gram226_run0Rows.map Grid.ofRows
private theorem box12112_28_gram226_run0_eq : (box12112_28_gram216_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_28_gram226_run0 := by decide +kernel

private theorem box12112_28_gram226_run : box12112_28_gram216_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_28_gram226_run0 :=
  box12112_28_gram226_run0_eq

private def box12112_28_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram226_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram226_left : Option (Grid 12) := box12112_28_gram226_leftRows.map Grid.ofRows
private theorem box12112_28_gram226_left_eq : splitChild? row12112Orientation.signs box12112_28_gram226_run0 0 0 2 3 (34898502095956) false = box12112_28_gram226_left := by decide +kernel

private def box12112_28_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram226_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram226_right : Option (Grid 12) := box12112_28_gram226_rightRows.map Grid.ofRows
private theorem box12112_28_gram226_right_eq : splitChild? row12112Orientation.signs box12112_28_gram226_run0 0 0 2 3 (34898502095956) true = box12112_28_gram226_right := by decide +kernel

private def box12112_28_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram226_left.bind (run row12112Orientation.signs 32 0x91749164615474b2b432743164314231431054ba43b2b43242514051431054bab532b43242514051431054bab563b263b372405154bab563b263b372b2635163b372917265327132513242109286b2767683728353828632613250322130))).map Grid.toRows)
private def box12112_28_gram227_run0 : Option (Grid 12) := box12112_28_gram227_run0Rows.map Grid.ofRows
private theorem box12112_28_gram227_run0_eq : (box12112_28_gram226_left.bind (run row12112Orientation.signs 32 0x91749164615474b2b432743164314231431054ba43b2b43242514051431054bab532b43242514051431054bab563b263b372405154bab563b263b372b2635163b372917265327132513242109286b2767683728353828632613250322130)) = box12112_28_gram227_run0 := by decide +kernel

private def box12112_28_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram227_run0.bind (run row12112Orientation.signs 15 0x91749164615474b2b432743164314231431054ba43b2b432425140514310))).map Grid.toRows)
private def box12112_28_gram227_run32 : Option (Grid 12) := box12112_28_gram227_run32Rows.map Grid.ofRows
private theorem box12112_28_gram227_run32_eq : (box12112_28_gram227_run0.bind (run row12112Orientation.signs 15 0x91749164615474b2b432743164314231431054ba43b2b432425140514310)) = box12112_28_gram227_run32 := by decide +kernel

private theorem box12112_28_gram227_run : box12112_28_gram226_left.bind (run row12112Orientation.signs 47 0x91749164615474b2b432743164314231431054ba43b2b43242514051431054bab532b43242514051431054bab563b263b372405154bab563b263b372b2635163b372917265327132513242109286b2767683728353828632613250322130) = box12112_28_gram227_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x91749164615474b2b432743164314231431054ba43b2b43242514051431054bab532b43242514051431054bab563b263b372405154bab563b263b372b2635163b372917265327132513242109286b2767683728353828632613250322130 box12112_28_gram227_run0_eq (box12112_28_gram227_run32_eq)

def box12112_28_gram227 : Tree 12 := .close 47 0x91749164615474b2b432743164314231431054ba43b2b43242514051431054bab532b43242514051431054bab563b263b372405154bab563b263b372b2635163b372917265327132513242109286b2767683728353828632613250322130
private theorem box12112_28_gram227_checked : box12112_28_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram227_run (by decide +kernel)

private def box12112_28_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram226_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b432428143618490648043104210b263b3724081b263849190719086b37680739172906276328132713270329286728381638632613260322130))).map Grid.toRows)
private def box12112_28_gram228_run0 : Option (Grid 12) := box12112_28_gram228_run0Rows.map Grid.ofRows
private theorem box12112_28_gram228_run0_eq : (box12112_28_gram226_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b432428143618490648043104210b263b3724081b263849190719086b37680739172906276328132713270329286728381638632613260322130)) = box12112_28_gram228_run0 := by decide +kernel

private def box12112_28_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram228_run0.bind (run row12112Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box12112_28_gram228_run32 : Option (Grid 12) := box12112_28_gram228_run32Rows.map Grid.ofRows
private theorem box12112_28_gram228_run32_eq : (box12112_28_gram228_run0.bind (run row12112Orientation.signs 1 0x42b3)) = box12112_28_gram228_run32 := by decide +kernel

private theorem box12112_28_gram228_run : box12112_28_gram226_right.bind (run row12112Orientation.signs 33 0x42b3b2634263b372b432428143618490648043104210b263b3724081b263849190719086b37680739172906276328132713270329286728381638632613260322130) = box12112_28_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x42b3b2634263b372b432428143618490648043104210b263b3724081b263849190719086b37680739172906276328132713270329286728381638632613260322130 box12112_28_gram228_run0_eq (box12112_28_gram228_run32_eq)

def box12112_28_gram228 : Tree 12 := .close 33 0x42b3b2634263b372b432428143618490648043104210b263b3724081b263849190719086b37680739172906276328132713270329286728381638632613260322130
private theorem box12112_28_gram228_checked : box12112_28_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram228_run (by decide +kernel)

def box12112_28_gram226 : Tree 12 := .split 1 0x8652 2 3 (34898502095956) box12112_28_gram227 box12112_28_gram228
private theorem box12112_28_gram226_checked : box12112_28_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram226_run box12112_28_gram226_left_eq box12112_28_gram226_right_eq box12112_28_gram227_checked box12112_28_gram228_checked

def box12112_28_gram216 : Tree 12 := .split 0 0x0 2 8 (-152780222060812) box12112_28_gram217 box12112_28_gram226
private theorem box12112_28_gram216_checked : box12112_28_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram216_run box12112_28_gram216_left_eq box12112_28_gram216_right_eq box12112_28_gram217_checked box12112_28_gram226_checked

private def box12112_28_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram215_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_28_gram229_run0 : Option (Grid 12) := box12112_28_gram229_run0Rows.map Grid.ofRows
private theorem box12112_28_gram229_run0_eq : (box12112_28_gram215_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_28_gram229_run0 := by decide +kernel

private theorem box12112_28_gram229_run : box12112_28_gram215_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_28_gram229_run0 :=
  box12112_28_gram229_run0_eq

private def box12112_28_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram229_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram229_left : Option (Grid 12) := box12112_28_gram229_leftRows.map Grid.ofRows
private theorem box12112_28_gram229_left_eq : splitChild? row12112Orientation.signs box12112_28_gram229_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram229_left := by decide +kernel

private def box12112_28_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram229_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram229_right : Option (Grid 12) := box12112_28_gram229_rightRows.map Grid.ofRows
private theorem box12112_28_gram229_right_eq : splitChild? row12112Orientation.signs box12112_28_gram229_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram229_right := by decide +kernel

private def box12112_28_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram229_left.bind (run row12112Orientation.signs 9 0x7132b3877285753292867283b86350828632))).map Grid.toRows)
private def box12112_28_gram230_run0 : Option (Grid 12) := box12112_28_gram230_run0Rows.map Grid.ofRows
private theorem box12112_28_gram230_run0_eq : (box12112_28_gram229_left.bind (run row12112Orientation.signs 9 0x7132b3877285753292867283b86350828632)) = box12112_28_gram230_run0 := by decide +kernel

private theorem box12112_28_gram230_run : box12112_28_gram229_left.bind (run row12112Orientation.signs 9 0x7132b3877285753292867283b86350828632) = box12112_28_gram230_run0 :=
  box12112_28_gram230_run0_eq

private def box12112_28_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram230_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram230_left : Option (Grid 12) := box12112_28_gram230_leftRows.map Grid.ofRows
private theorem box12112_28_gram230_left_eq : splitChild? row12112Orientation.signs box12112_28_gram230_run0 0 0 2 3 (34898502095956) false = box12112_28_gram230_left := by decide +kernel

private def box12112_28_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram230_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram230_right : Option (Grid 12) := box12112_28_gram230_rightRows.map Grid.ofRows
private theorem box12112_28_gram230_right_eq : splitChild? row12112Orientation.signs box12112_28_gram230_run0 0 0 2 3 (34898502095956) true = box12112_28_gram230_right := by decide +kernel

private def box12112_28_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram230_left.bind (run row12112Orientation.signs 7 0xb3767632b1657283865265322130))).map Grid.toRows)
private def box12112_28_gram231_run0 : Option (Grid 12) := box12112_28_gram231_run0Rows.map Grid.ofRows
private theorem box12112_28_gram231_run0_eq : (box12112_28_gram230_left.bind (run row12112Orientation.signs 7 0xb3767632b1657283865265322130)) = box12112_28_gram231_run0 := by decide +kernel

private theorem box12112_28_gram231_run : box12112_28_gram230_left.bind (run row12112Orientation.signs 7 0xb3767632b1657283865265322130) = box12112_28_gram231_run0 :=
  box12112_28_gram231_run0_eq

private def box12112_28_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram231_run0 0 0 3 6 (-8448877442674) false).map Grid.toRows)
private def box12112_28_gram231_left : Option (Grid 12) := box12112_28_gram231_leftRows.map Grid.ofRows
private theorem box12112_28_gram231_left_eq : splitChild? row12112Orientation.signs box12112_28_gram231_run0 0 0 3 6 (-8448877442674) false = box12112_28_gram231_left := by decide +kernel

private def box12112_28_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram231_run0 0 0 3 6 (-8448877442674) true).map Grid.toRows)
private def box12112_28_gram231_right : Option (Grid 12) := box12112_28_gram231_rightRows.map Grid.ofRows
private theorem box12112_28_gram231_right_eq : splitChild? row12112Orientation.signs box12112_28_gram231_run0 0 0 3 6 (-8448877442674) true = box12112_28_gram231_right := by decide +kernel

private def box12112_28_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram231_left.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2638632763265326132))).map Grid.toRows)
private def box12112_28_gram232_run0 : Option (Grid 12) := box12112_28_gram232_run0Rows.map Grid.ofRows
private theorem box12112_28_gram232_run0_eq : (box12112_28_gram231_left.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2638632763265326132)) = box12112_28_gram232_run0 := by decide +kernel

private theorem box12112_28_gram232_run : box12112_28_gram231_left.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2638632763265326132) = box12112_28_gram232_run0 :=
  box12112_28_gram232_run0_eq

private def box12112_28_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram232_run0 0 0 2 8 (-158416670233635) false).map Grid.toRows)
private def box12112_28_gram232_left : Option (Grid 12) := box12112_28_gram232_leftRows.map Grid.ofRows
private theorem box12112_28_gram232_left_eq : splitChild? row12112Orientation.signs box12112_28_gram232_run0 0 0 2 8 (-158416670233635) false = box12112_28_gram232_left := by decide +kernel

private def box12112_28_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram232_run0 0 0 2 8 (-158416670233635) true).map Grid.toRows)
private def box12112_28_gram232_right : Option (Grid 12) := box12112_28_gram232_rightRows.map Grid.ofRows
private theorem box12112_28_gram232_right_eq : splitChild? row12112Orientation.signs box12112_28_gram232_run0 0 0 2 8 (-158416670233635) true = box12112_28_gram232_right := by decide +kernel

private def box12112_28_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram232_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b3727132a72151bab1a5a2857285a194b5637563b2635163b372a172917276326532b13271329286a8b5a285728575837283b2635382b372b8328632))).map Grid.toRows)
private def box12112_28_gram233_run0 : Option (Grid 12) := box12112_28_gram233_run0Rows.map Grid.ofRows
private theorem box12112_28_gram233_run0_eq : (box12112_28_gram232_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b3727132a72151bab1a5a2857285a194b5637563b2635163b372a172917276326532b13271329286a8b5a285728575837283b2635382b372b8328632)) = box12112_28_gram233_run0 := by decide +kernel

private def box12112_28_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram233_run0.bind (run row12112Orientation.signs 2 0x51baa1b7))).map Grid.toRows)
private def box12112_28_gram233_run32 : Option (Grid 12) := box12112_28_gram233_run32Rows.map Grid.ofRows
private theorem box12112_28_gram233_run32_eq : (box12112_28_gram233_run0.bind (run row12112Orientation.signs 2 0x51baa1b7)) = box12112_28_gram233_run32 := by decide +kernel

private theorem box12112_28_gram233_run : box12112_28_gram232_left.bind (run row12112Orientation.signs 34 0x51baa1b7b1a5b563b3727132a72151bab1a5a2857285a194b5637563b2635163b372a172917276326532b13271329286a8b5a285728575837283b2635382b372b8328632) = box12112_28_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b7b1a5b563b3727132a72151bab1a5a2857285a194b5637563b2635163b372a172917276326532b13271329286a8b5a285728575837283b2635382b372b8328632 box12112_28_gram233_run0_eq (box12112_28_gram233_run32_eq)

def box12112_28_gram233 : Tree 12 := .close 34 0x51baa1b7b1a5b563b3727132a72151bab1a5a2857285a194b5637563b2635163b372a172917276326532b13271329286a8b5a285728575837283b2635382b372b8328632
private theorem box12112_28_gram233_checked : box12112_28_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram233_run (by decide +kernel)

private def box12112_28_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram232_right.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b17291726532813292867283b26381635382b3728632))).map Grid.toRows)
private def box12112_28_gram234_run0 : Option (Grid 12) := box12112_28_gram234_run0Rows.map Grid.ofRows
private theorem box12112_28_gram234_run0_eq : (box12112_28_gram232_right.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b17291726532813292867283b26381635382b3728632)) = box12112_28_gram234_run0 := by decide +kernel

private theorem box12112_28_gram234_run : box12112_28_gram232_right.bind (run row12112Orientation.signs 21 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b17291726532813292867283b26381635382b3728632) = box12112_28_gram234_run0 :=
  box12112_28_gram234_run0_eq

def box12112_28_gram234 : Tree 12 := .close 21 0x51baa1b8a8b5b1a5a194b563b1635163b872b372b17291726532813292867283b26381635382b3728632
private theorem box12112_28_gram234_checked : box12112_28_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram234_run (by decide +kernel)

def box12112_28_gram232 : Tree 12 := .split 24 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b37272857563b2638632763265326132 2 8 (-158416670233635) box12112_28_gram233 box12112_28_gram234
private theorem box12112_28_gram232_checked : box12112_28_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram232_run box12112_28_gram232_left_eq box12112_28_gram232_right_eq box12112_28_gram233_checked box12112_28_gram234_checked

private def box12112_28_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b863b263b372b263b372a05272857563b2635062653261326032))).map Grid.toRows)
private def box12112_28_gram235_run0 : Option (Grid 12) := box12112_28_gram235_run0Rows.map Grid.ofRows
private theorem box12112_28_gram235_run0_eq : (box12112_28_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b863b263b372b263b372a05272857563b2635062653261326032)) = box12112_28_gram235_run0 := by decide +kernel

private theorem box12112_28_gram235_run : box12112_28_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b863b263b372b263b372a05272857563b2635062653261326032) = box12112_28_gram235_run0 :=
  box12112_28_gram235_run0_eq

private def box12112_28_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram235_run0 0 0 2 8 (-158416670233635) false).map Grid.toRows)
private def box12112_28_gram235_left : Option (Grid 12) := box12112_28_gram235_leftRows.map Grid.ofRows
private theorem box12112_28_gram235_left_eq : splitChild? row12112Orientation.signs box12112_28_gram235_run0 0 0 2 8 (-158416670233635) false = box12112_28_gram235_left := by decide +kernel

private def box12112_28_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram235_run0 0 0 2 8 (-158416670233635) true).map Grid.toRows)
private def box12112_28_gram235_right : Option (Grid 12) := box12112_28_gram235_rightRows.map Grid.ofRows
private theorem box12112_28_gram235_right_eq : splitChild? row12112Orientation.signs box12112_28_gram235_run0 0 0 2 8 (-158416670233635) true = box12112_28_gram235_right := by decide +kernel

private def box12112_28_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram235_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b5728575837283b863b563b26381635163b06353825082b372865286328032))).map Grid.toRows)
private def box12112_28_gram236_run0 : Option (Grid 12) := box12112_28_gram236_run0Rows.map Grid.ofRows
private theorem box12112_28_gram236_run0_eq : (box12112_28_gram235_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b5728575837283b863b563b26381635163b06353825082b372865286328032)) = box12112_28_gram236_run0 := by decide +kernel

private theorem box12112_28_gram236_run : box12112_28_gram235_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b5728575837283b863b563b26381635163b06353825082b372865286328032) = box12112_28_gram236_run0 :=
  box12112_28_gram236_run0_eq

def box12112_28_gram236 : Tree 12 := .close 32 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b5728575837283b863b563b26381635163b06353825082b372865286328032
private theorem box12112_28_gram236_checked : box12112_28_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram236_run (by decide +kernel)

private def box12112_28_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram235_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917265328132713292867283816353828632))).map Grid.toRows)
private def box12112_28_gram237_run0 : Option (Grid 12) := box12112_28_gram237_run0Rows.map Grid.ofRows
private theorem box12112_28_gram237_run0_eq : (box12112_28_gram235_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917265328132713292867283816353828632)) = box12112_28_gram237_run0 := by decide +kernel

private theorem box12112_28_gram237_run : box12112_28_gram235_right.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917265328132713292867283816353828632) = box12112_28_gram237_run0 :=
  box12112_28_gram237_run0_eq

def box12112_28_gram237 : Tree 12 := .close 19 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917265328132713292867283816353828632
private theorem box12112_28_gram237_checked : box12112_28_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram237_run (by decide +kernel)

def box12112_28_gram235 : Tree 12 := .split 15 0xb263b372b863b263b372b263b372a05272857563b2635062653261326032 2 8 (-158416670233635) box12112_28_gram236 box12112_28_gram237
private theorem box12112_28_gram235_checked : box12112_28_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram235_run box12112_28_gram235_left_eq box12112_28_gram235_right_eq box12112_28_gram236_checked box12112_28_gram237_checked

def box12112_28_gram231 : Tree 12 := .split 7 0xb3767632b1657283865265322130 3 6 (-8448877442674) box12112_28_gram232 box12112_28_gram235
private theorem box12112_28_gram231_checked : box12112_28_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram231_run box12112_28_gram231_left_eq box12112_28_gram231_right_eq box12112_28_gram232_checked box12112_28_gram235_checked

private def box12112_28_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram230_right.bind (run row12112Orientation.signs 32 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a172936275327132703284919271a251b8605120b387819692867285a19472839183b863b263b06353829362b16250628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_28_gram238_run0 : Option (Grid 12) := box12112_28_gram238_run0Rows.map Grid.ofRows
private theorem box12112_28_gram238_run0_eq : (box12112_28_gram230_right.bind (run row12112Orientation.signs 32 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a172936275327132703284919271a251b8605120b387819692867285a19472839183b863b263b06353829362b16250628652815286327532653281327132613251328032603292712130)) = box12112_28_gram238_run0 := by decide +kernel

private def box12112_28_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram238_run0.bind (run row12112Orientation.signs 32 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a1729362753271327032))).map Grid.toRows)
private def box12112_28_gram238_run32 : Option (Grid 12) := box12112_28_gram238_run32Rows.map Grid.ofRows
private theorem box12112_28_gram238_run32_eq : (box12112_28_gram238_run0.bind (run row12112Orientation.signs 32 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a1729362753271327032)) = box12112_28_gram238_run32 := by decide +kernel

private def box12112_28_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram238_run32.bind (run row12112Orientation.signs 20 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a321))).map Grid.toRows)
private def box12112_28_gram238_run64 : Option (Grid 12) := box12112_28_gram238_run64Rows.map Grid.ofRows
private theorem box12112_28_gram238_run64_eq : (box12112_28_gram238_run32.bind (run row12112Orientation.signs 20 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a321)) = box12112_28_gram238_run64 := by decide +kernel

private theorem box12112_28_gram238_run : box12112_28_gram230_right.bind (run row12112Orientation.signs 84 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a172936275327132703284919271a251b8605120b387819692867285a19472839183b863b263b06353829362b16250628652815286327532653281327132613251328032603292712130) = box12112_28_gram238_run64 :=
  run_from_eq row12112Orientation.signs 32 52 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a172936275327132703284919271a251b8605120b387819692867285a19472839183b863b263b06353829362b16250628652815286327532653281327132613251328032603292712130 box12112_28_gram238_run0_eq (run_from_eq row12112Orientation.signs 32 20 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a1729362753271327032 box12112_28_gram238_run32_eq (box12112_28_gram238_run64_eq))

def box12112_28_gram238 : Tree 12 := .close 84 0xa052a032a271a721a321a1b7b1a4a164a653a253a172b432b13271326491648143814281a251a32184904210a3b7b387a3877285a1949183b263b372a172936290627532408192719071a251a941a721b860b38772859183b263b063b372a172936275327132703284919271a251b8605120b387819692867285a19472839183b863b263b06353829362b16250628652815286327532653281327132613251328032603292712130
private theorem box12112_28_gram238_checked : box12112_28_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram238_run (by decide +kernel)

def box12112_28_gram230 : Tree 12 := .split 9 0x7132b3877285753292867283b86350828632 2 3 (34898502095956) box12112_28_gram231 box12112_28_gram238
private theorem box12112_28_gram230_checked : box12112_28_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram230_run box12112_28_gram230_left_eq box12112_28_gram230_right_eq box12112_28_gram231_checked box12112_28_gram238_checked

private def box12112_28_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram229_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b173b263b376867376327283))).map Grid.toRows)
private def box12112_28_gram239_run0 : Option (Grid 12) := box12112_28_gram239_run0Rows.map Grid.ofRows
private theorem box12112_28_gram239_run0_eq : (box12112_28_gram229_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b173b263b376867376327283)) = box12112_28_gram239_run0 := by decide +kernel

private theorem box12112_28_gram239_run : box12112_28_gram229_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b173b263b376867376327283) = box12112_28_gram239_run0 :=
  box12112_28_gram239_run0_eq

private def box12112_28_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram239_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram239_left : Option (Grid 12) := box12112_28_gram239_leftRows.map Grid.ofRows
private theorem box12112_28_gram239_left_eq : splitChild? row12112Orientation.signs box12112_28_gram239_run0 0 0 2 3 (34898502095956) false = box12112_28_gram239_left := by decide +kernel

private def box12112_28_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram239_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram239_right : Option (Grid 12) := box12112_28_gram239_rightRows.map Grid.ofRows
private theorem box12112_28_gram239_right_eq : splitChild? row12112Orientation.signs box12112_28_gram239_run0 0 0 2 3 (34898502095956) true = box12112_28_gram239_right := by decide +kernel

private def box12112_28_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram239_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab4324251405154bab563b263b37265328132513242107283b263816351635382b3728632613250322130))).map Grid.toRows)
private def box12112_28_gram240_run0 : Option (Grid 12) := box12112_28_gram240_run0Rows.map Grid.ofRows
private theorem box12112_28_gram240_run0_eq : (box12112_28_gram239_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab4324251405154bab563b263b37265328132513242107283b263816351635382b3728632613250322130)) = box12112_28_gram240_run0 := by decide +kernel

private theorem box12112_28_gram240_run : box12112_28_gram239_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab4324251405154bab563b263b37265328132513242107283b263816351635382b3728632613250322130) = box12112_28_gram240_run0 :=
  box12112_28_gram240_run0_eq

def box12112_28_gram240 : Tree 12 := .close 32 0x51baa1b8a8b5b1a4a154b832b432b1324251431054bab4324251405154bab563b263b37265328132513242107283b263816351635382b3728632613250322130
private theorem box12112_28_gram240_checked : box12112_28_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram240_run (by decide +kernel)

private def box12112_28_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram239_right.bind (run row12112Orientation.signs 24 0xb1a5a19491839362b132927151bab1a5a194b563b263b3729172b1327132513292867283b263b3728632653281322130))).map Grid.toRows)
private def box12112_28_gram241_run0 : Option (Grid 12) := box12112_28_gram241_run0Rows.map Grid.ofRows
private theorem box12112_28_gram241_run0_eq : (box12112_28_gram239_right.bind (run row12112Orientation.signs 24 0xb1a5a19491839362b132927151bab1a5a194b563b263b3729172b1327132513292867283b263b3728632653281322130)) = box12112_28_gram241_run0 := by decide +kernel

private theorem box12112_28_gram241_run : box12112_28_gram239_right.bind (run row12112Orientation.signs 24 0xb1a5a19491839362b132927151bab1a5a194b563b263b3729172b1327132513292867283b263b3728632653281322130) = box12112_28_gram241_run0 :=
  box12112_28_gram241_run0_eq

def box12112_28_gram241 : Tree 12 := .close 24 0xb1a5a19491839362b132927151bab1a5a194b563b263b3729172b1327132513292867283b263b3728632653281322130
private theorem box12112_28_gram241_checked : box12112_28_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram241_run (by decide +kernel)

def box12112_28_gram239 : Tree 12 := .split 10 0xb263b372b263b372b173b263b376867376327283 2 3 (34898502095956) box12112_28_gram240 box12112_28_gram241
private theorem box12112_28_gram239_checked : box12112_28_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram239_run box12112_28_gram239_left_eq box12112_28_gram239_right_eq box12112_28_gram240_checked box12112_28_gram241_checked

def box12112_28_gram229 : Tree 12 := .split 2 0x86526532 2 8 (-152780222060812) box12112_28_gram230 box12112_28_gram239
private theorem box12112_28_gram229_checked : box12112_28_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram229_run box12112_28_gram229_left_eq box12112_28_gram229_right_eq box12112_28_gram230_checked box12112_28_gram239_checked

def box12112_28_gram215 : Tree 12 := .split 6 0x728575327563763272836532 3 6 (-14329785043531) box12112_28_gram216 box12112_28_gram229
theorem box12112_28_gram215_checked : box12112_28_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram215_run box12112_28_gram215_left_eq box12112_28_gram215_right_eq box12112_28_gram216_checked box12112_28_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
