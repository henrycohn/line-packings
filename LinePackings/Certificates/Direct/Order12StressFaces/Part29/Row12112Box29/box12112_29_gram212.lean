module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram211_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_29_gram212_run0 : Option (Grid 12) := box12112_29_gram212_run0Rows.map Grid.ofRows
private theorem box12112_29_gram212_run0_eq : (box12112_29_gram211_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_29_gram212_run0 := by decide +kernel

private theorem box12112_29_gram212_run : box12112_29_gram211_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_29_gram212_run0 :=
  box12112_29_gram212_run0_eq

private def box12112_29_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram212_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram212_left : Option (Grid 12) := box12112_29_gram212_leftRows.map Grid.ofRows
private theorem box12112_29_gram212_left_eq : splitChild? row12112Orientation.signs box12112_29_gram212_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram212_left := by decide +kernel

private def box12112_29_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram212_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram212_right : Option (Grid 12) := box12112_29_gram212_rightRows.map Grid.ofRows
private theorem box12112_29_gram212_right_eq : splitChild? row12112Orientation.signs box12112_29_gram212_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram212_right := by decide +kernel

private def box12112_29_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram212_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632))).map Grid.toRows)
private def box12112_29_gram213_run0 : Option (Grid 12) := box12112_29_gram213_run0Rows.map Grid.ofRows
private theorem box12112_29_gram213_run0_eq : (box12112_29_gram212_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632)) = box12112_29_gram213_run0 := by decide +kernel

private theorem box12112_29_gram213_run : box12112_29_gram212_left.bind (run row12112Orientation.signs 6 0x713272857532928672838632) = box12112_29_gram213_run0 :=
  box12112_29_gram213_run0_eq

private def box12112_29_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram213_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram213_left : Option (Grid 12) := box12112_29_gram213_leftRows.map Grid.ofRows
private theorem box12112_29_gram213_left_eq : splitChild? row12112Orientation.signs box12112_29_gram213_run0 0 0 2 3 (35376218787846) false = box12112_29_gram213_left := by decide +kernel

private def box12112_29_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram213_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram213_right : Option (Grid 12) := box12112_29_gram213_rightRows.map Grid.ofRows
private theorem box12112_29_gram213_right_eq : splitChild? row12112Orientation.signs box12112_29_gram213_run0 0 0 2 3 (35376218787846) true = box12112_29_gram213_right := by decide +kernel

private def box12112_29_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram213_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_29_gram214_run0 : Option (Grid 12) := box12112_29_gram214_run0Rows.map Grid.ofRows
private theorem box12112_29_gram214_run0_eq : (box12112_29_gram213_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_29_gram214_run0 := by decide +kernel

private theorem box12112_29_gram214_run : box12112_29_gram213_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_29_gram214_run0 :=
  box12112_29_gram214_run0_eq

private def box12112_29_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram214_run0 0 0 3 6 (-19732024956193) false).map Grid.toRows)
private def box12112_29_gram214_left : Option (Grid 12) := box12112_29_gram214_leftRows.map Grid.ofRows
private theorem box12112_29_gram214_left_eq : splitChild? row12112Orientation.signs box12112_29_gram214_run0 0 0 3 6 (-19732024956193) false = box12112_29_gram214_left := by decide +kernel

private def box12112_29_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram214_run0 0 0 3 6 (-19732024956193) true).map Grid.toRows)
private def box12112_29_gram214_right : Option (Grid 12) := box12112_29_gram214_rightRows.map Grid.ofRows
private theorem box12112_29_gram214_right_eq : splitChild? row12112Orientation.signs box12112_29_gram214_run0 0 0 3 6 (-19732024956193) true = box12112_29_gram214_right := by decide +kernel

private def box12112_29_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram214_left.bind (run row12112Orientation.signs 3 0x506261326032))).map Grid.toRows)
private def box12112_29_gram215_run0 : Option (Grid 12) := box12112_29_gram215_run0Rows.map Grid.ofRows
private theorem box12112_29_gram215_run0_eq : (box12112_29_gram214_left.bind (run row12112Orientation.signs 3 0x506261326032)) = box12112_29_gram215_run0 := by decide +kernel

private theorem box12112_29_gram215_run : box12112_29_gram214_left.bind (run row12112Orientation.signs 3 0x506261326032) = box12112_29_gram215_run0 :=
  box12112_29_gram215_run0_eq

private def box12112_29_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram215_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram215_left : Option (Grid 12) := box12112_29_gram215_leftRows.map Grid.ofRows
private theorem box12112_29_gram215_left_eq : splitChild? row12112Orientation.signs box12112_29_gram215_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram215_left := by decide +kernel

private def box12112_29_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram215_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram215_right : Option (Grid 12) := box12112_29_gram215_rightRows.map Grid.ofRows
private theorem box12112_29_gram215_right_eq : splitChild? row12112Orientation.signs box12112_29_gram215_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram215_right := by decide +kernel

private def box12112_29_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram215_left.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582a1728491439192719783b26381636197b376a285728593659065a194958291727632753265327132703292719286728576837583728353825082865286328032))).map Grid.toRows)
private def box12112_29_gram216_run0 : Option (Grid 12) := box12112_29_gram216_run0Rows.map Grid.ofRows
private theorem box12112_29_gram216_run0_eq : (box12112_29_gram215_left.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582a1728491439192719783b26381636197b376a285728593659065a194958291727632753265327132703292719286728576837583728353825082865286328032)) = box12112_29_gram216_run0 := by decide +kernel

private def box12112_29_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram216_run0.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582))).map Grid.toRows)
private def box12112_29_gram216_run32 : Option (Grid 12) := box12112_29_gram216_run32Rows.map Grid.ofRows
private theorem box12112_29_gram216_run32_eq : (box12112_29_gram216_run0.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582)) = box12112_29_gram216_run32 := by decide +kernel

private def box12112_29_gram216_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram216_run32.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984))).map Grid.toRows)
private def box12112_29_gram216_run64 : Option (Grid 12) := box12112_29_gram216_run64Rows.map Grid.ofRows
private theorem box12112_29_gram216_run64_eq : (box12112_29_gram216_run32.bind (run row12112Orientation.signs 32 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984)) = box12112_29_gram216_run64 := by decide +kernel

private def box12112_29_gram216_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram216_run64.bind (run row12112Orientation.signs 2 0xa432a271))).map Grid.toRows)
private def box12112_29_gram216_run96 : Option (Grid 12) := box12112_29_gram216_run96Rows.map Grid.ofRows
private theorem box12112_29_gram216_run96_eq : (box12112_29_gram216_run64.bind (run row12112Orientation.signs 2 0xa432a271)) = box12112_29_gram216_run96 := by decide +kernel

private theorem box12112_29_gram216_run : box12112_29_gram215_left.bind (run row12112Orientation.signs 98 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582a1728491439192719783b26381636197b376a285728593659065a194958291727632753265327132703292719286728576837583728353825082865286328032) = box12112_29_gram216_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582a1728491439192719783b26381636197b376a285728593659065a194958291727632753265327132703292719286728576837583728353825082865286328032 box12112_29_gram216_run0_eq (run_from_eq row12112Orientation.signs 32 34 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582 box12112_29_gram216_run32_eq (run_from_eq row12112Orientation.signs 32 2 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984 box12112_29_gram216_run64_eq (box12112_29_gram216_run96_eq)))

def box12112_29_gram216 : Tree 12 := .close 98 0xa432a271436172a461a4a16464a342a34263a163a653a253a3724372a742a342743264324271432174ba4263a253b43264324231a721a3214321439861979365a194a984b2634263a2539582b372a3414321849064804398a3b742966481408192719071849090659783b2638163b372a1729172408190714031a7214398619793659582a1728491439192719783b26381636197b376a285728593659065a194958291727632753265327132703292719286728576837583728353825082865286328032
private theorem box12112_29_gram216_checked : box12112_29_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram215_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram216_run (by decide +kernel)

private def box12112_29_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram215_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8a0b7a8b5b563b263b063b872b372b263b372b863b263b163b372a051a721a194b263516391726532713270329286b376a2857683728381635382508286328032))).map Grid.toRows)
private def box12112_29_gram217_run0 : Option (Grid 12) := box12112_29_gram217_run0Rows.map Grid.ofRows
private theorem box12112_29_gram217_run0_eq : (box12112_29_gram215_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8a0b7a8b5b563b263b063b872b372b263b372b863b263b163b372a051a721a194b263516391726532713270329286b376a2857683728381635382508286328032)) = box12112_29_gram217_run0 := by decide +kernel

private def box12112_29_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram217_run0.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8))).map Grid.toRows)
private def box12112_29_gram217_run32 : Option (Grid 12) := box12112_29_gram217_run32Rows.map Grid.ofRows
private theorem box12112_29_gram217_run32_eq : (box12112_29_gram217_run0.bind (run row12112Orientation.signs 28 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8)) = box12112_29_gram217_run32 := by decide +kernel

private theorem box12112_29_gram217_run : box12112_29_gram215_right.bind (run row12112Orientation.signs 60 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8a0b7a8b5b563b263b063b872b372b263b372b863b263b163b372a051a721a194b263516391726532713270329286b376a2857683728381635382508286328032) = box12112_29_gram217_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8a0b7a8b5b563b263b063b872b372b263b372b863b263b163b372a051a721a194b263516391726532713270329286b376a2857683728381635382508286328032 box12112_29_gram217_run0_eq (box12112_29_gram217_run32_eq)

def box12112_29_gram217 : Tree 12 := .close 60 0xb1a2a152a2b1a251a15051baa1b8a0b8a8b5b1a5a194b563b872b372a941a15051baa0b8a8b5b1a5b563b263b063b872b372b132a150a0b8a0b7a8b5b563b263b063b872b372b263b372b863b263b163b372a051a721a194b263516391726532713270329286b376a2857683728381635382508286328032
private theorem box12112_29_gram217_checked : box12112_29_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram215_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram217_run (by decide +kernel)

def box12112_29_gram215 : Tree 12 := .split 3 0x506261326032 2 8 (-158703775689132) box12112_29_gram216 box12112_29_gram217
private theorem box12112_29_gram215_checked : box12112_29_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram215_run box12112_29_gram215_left_eq box12112_29_gram215_right_eq box12112_29_gram216_checked box12112_29_gram217_checked

private def box12112_29_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram214_right.bind (run row12112Orientation.signs 9 0x763272857563506286527632653261326032))).map Grid.toRows)
private def box12112_29_gram218_run0 : Option (Grid 12) := box12112_29_gram218_run0Rows.map Grid.ofRows
private theorem box12112_29_gram218_run0_eq : (box12112_29_gram214_right.bind (run row12112Orientation.signs 9 0x763272857563506286527632653261326032)) = box12112_29_gram218_run0 := by decide +kernel

private theorem box12112_29_gram218_run : box12112_29_gram214_right.bind (run row12112Orientation.signs 9 0x763272857563506286527632653261326032) = box12112_29_gram218_run0 :=
  box12112_29_gram218_run0_eq

private def box12112_29_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram218_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram218_left : Option (Grid 12) := box12112_29_gram218_leftRows.map Grid.ofRows
private theorem box12112_29_gram218_left_eq : splitChild? row12112Orientation.signs box12112_29_gram218_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram218_left := by decide +kernel

private def box12112_29_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram218_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram218_right : Option (Grid 12) := box12112_29_gram218_rightRows.map Grid.ofRows
private theorem box12112_29_gram218_right_eq : splitChild? row12112Orientation.signs box12112_29_gram218_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram218_right := by decide +kernel

private def box12112_29_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram218_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063b372b263b163b372b863b263b372a051b263b372b263b3729271a721a2857285a1947563b263516391726532713270329286b376768372835382508286328032))).map Grid.toRows)
private def box12112_29_gram219_run0 : Option (Grid 12) := box12112_29_gram219_run0Rows.map Grid.ofRows
private theorem box12112_29_gram219_run0_eq : (box12112_29_gram218_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063b372b263b163b372b863b263b372a051b263b372b263b3729271a721a2857285a1947563b263516391726532713270329286b376768372835382508286328032)) = box12112_29_gram219_run0 := by decide +kernel

private def box12112_29_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram219_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063))).map Grid.toRows)
private def box12112_29_gram219_run32 : Option (Grid 12) := box12112_29_gram219_run32Rows.map Grid.ofRows
private theorem box12112_29_gram219_run32_eq : (box12112_29_gram219_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063)) = box12112_29_gram219_run32 := by decide +kernel

private def box12112_29_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram219_run32.bind (run row12112Orientation.signs 8 0xb1a5a194b5a3b563b372a372a732b132))).map Grid.toRows)
private def box12112_29_gram219_run64 : Option (Grid 12) := box12112_29_gram219_run64Rows.map Grid.ofRows
private theorem box12112_29_gram219_run64_eq : (box12112_29_gram219_run32.bind (run row12112Orientation.signs 8 0xb1a5a194b5a3b563b372a372a732b132)) = box12112_29_gram219_run64 := by decide +kernel

private theorem box12112_29_gram219_run : box12112_29_gram218_left.bind (run row12112Orientation.signs 72 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063b372b263b163b372b863b263b372a051b263b372b263b3729271a721a2857285a1947563b263516391726532713270329286b376768372835382508286328032) = box12112_29_gram219_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063b372b263b163b372b863b263b372a051b263b372b263b3729271a721a2857285a1947563b263516391726532713270329286b376768372835382508286328032 box12112_29_gram219_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063 box12112_29_gram219_run32_eq (box12112_29_gram219_run64_eq))

def box12112_29_gram219 : Tree 12 := .close 72 0xb1a5a194b5a3b563b372a372a732b132a251a941a321a150a31051baa0b8a3b7a8b5b1a5a285a194b563b263b063b872b372b132a941a150a0b8a8b5b563b263b063b082b872b3729172a0b7b263b063b372b263b163b372b863b263b372a051b263b372b263b3729271a721a2857285a1947563b263516391726532713270329286b376768372835382508286328032
private theorem box12112_29_gram219_checked : box12112_29_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram219_run (by decide +kernel)

private def box12112_29_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram218_right.bind (run row12112Orientation.signs 32 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150a0b8a0b7a8b5b563b263b163b063b872b372b863b263b372a051a721a194b2635163b37291726532713270329286b276a2857683728381635382508286328032))).map Grid.toRows)
private def box12112_29_gram220_run0 : Option (Grid 12) := box12112_29_gram220_run0Rows.map Grid.ofRows
private theorem box12112_29_gram220_run0_eq : (box12112_29_gram218_right.bind (run row12112Orientation.signs 32 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150a0b8a0b7a8b5b563b263b163b063b872b372b863b263b372a051a721a194b2635163b37291726532713270329286b276a2857683728381635382508286328032)) = box12112_29_gram220_run0 := by decide +kernel

private def box12112_29_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram220_run0.bind (run row12112Orientation.signs 20 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150))).map Grid.toRows)
private def box12112_29_gram220_run32 : Option (Grid 12) := box12112_29_gram220_run32Rows.map Grid.ofRows
private theorem box12112_29_gram220_run32_eq : (box12112_29_gram220_run0.bind (run row12112Orientation.signs 20 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150)) = box12112_29_gram220_run32 := by decide +kernel

private theorem box12112_29_gram220_run : box12112_29_gram218_right.bind (run row12112Orientation.signs 52 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150a0b8a0b7a8b5b563b263b163b063b872b372b863b263b372a051a721a194b2635163b37291726532713270329286b276a2857683728381635382508286328032) = box12112_29_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150a0b8a0b7a8b5b563b263b163b063b872b372b863b263b372a051a721a194b2635163b37291726532713270329286b276a2857683728381635382508286328032 box12112_29_gram220_run0_eq (box12112_29_gram220_run32_eq)

def box12112_29_gram220 : Tree 12 := .close 52 0xb152b532b5a15321a15051baa1b8a0b8a8b5b1a5a194b563b263b063b872b372b132a051a941a150a0b8a0b7a8b5b563b263b163b063b872b372b863b263b372a051a721a194b2635163b37291726532713270329286b276a2857683728381635382508286328032
private theorem box12112_29_gram220_checked : box12112_29_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram220_run (by decide +kernel)

def box12112_29_gram218 : Tree 12 := .split 9 0x763272857563506286527632653261326032 2 8 (-158703775689132) box12112_29_gram219 box12112_29_gram220
private theorem box12112_29_gram218_checked : box12112_29_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram214_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram218_run box12112_29_gram218_left_eq box12112_29_gram218_right_eq box12112_29_gram219_checked box12112_29_gram220_checked

def box12112_29_gram214 : Tree 12 := .split 3 0x865265322130 3 6 (-19732024956193) box12112_29_gram215 box12112_29_gram218
private theorem box12112_29_gram214_checked : box12112_29_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram213_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram214_run box12112_29_gram214_left_eq box12112_29_gram214_right_eq box12112_29_gram215_checked box12112_29_gram218_checked

private def box12112_29_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram213_right.bind (run row12112Orientation.signs 23 0x63216194649164816197918393627632849192718196928672839183936281528632813271326132513292712130))).map Grid.toRows)
private def box12112_29_gram221_run0 : Option (Grid 12) := box12112_29_gram221_run0Rows.map Grid.ofRows
private theorem box12112_29_gram221_run0_eq : (box12112_29_gram213_right.bind (run row12112Orientation.signs 23 0x63216194649164816197918393627632849192718196928672839183936281528632813271326132513292712130)) = box12112_29_gram221_run0 := by decide +kernel

private theorem box12112_29_gram221_run : box12112_29_gram213_right.bind (run row12112Orientation.signs 23 0x63216194649164816197918393627632849192718196928672839183936281528632813271326132513292712130) = box12112_29_gram221_run0 :=
  box12112_29_gram221_run0_eq

def box12112_29_gram221 : Tree 12 := .close 23 0x63216194649164816197918393627632849192718196928672839183936281528632813271326132513292712130
private theorem box12112_29_gram221_checked : box12112_29_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram221_run (by decide +kernel)

def box12112_29_gram213 : Tree 12 := .split 6 0x713272857532928672838632 2 3 (35376218787846) box12112_29_gram214 box12112_29_gram221
private theorem box12112_29_gram213_checked : box12112_29_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram213_run box12112_29_gram213_left_eq box12112_29_gram213_right_eq box12112_29_gram214_checked box12112_29_gram221_checked

private def box12112_29_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram212_right.bind (run row12112Orientation.signs 3 0x728350828652))).map Grid.toRows)
private def box12112_29_gram222_run0 : Option (Grid 12) := box12112_29_gram222_run0Rows.map Grid.ofRows
private theorem box12112_29_gram222_run0_eq : (box12112_29_gram212_right.bind (run row12112Orientation.signs 3 0x728350828652)) = box12112_29_gram222_run0 := by decide +kernel

private theorem box12112_29_gram222_run : box12112_29_gram212_right.bind (run row12112Orientation.signs 3 0x728350828652) = box12112_29_gram222_run0 :=
  box12112_29_gram222_run0_eq

private def box12112_29_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram222_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram222_left : Option (Grid 12) := box12112_29_gram222_leftRows.map Grid.ofRows
private theorem box12112_29_gram222_left_eq : splitChild? row12112Orientation.signs box12112_29_gram222_run0 0 0 2 3 (35376218787846) false = box12112_29_gram222_left := by decide +kernel

private def box12112_29_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram222_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram222_right : Option (Grid 12) := box12112_29_gram222_rightRows.map Grid.ofRows
private theorem box12112_29_gram222_right_eq : splitChild? row12112Orientation.signs box12112_29_gram222_run0 0 0 2 3 (35376218787846) true = box12112_29_gram222_right := by decide +kernel

private def box12112_29_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram222_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b4324251431054baa3b5a385b372b532405154baa8b5a285b263b372b832b532b263b372b263b372b263b1635163b372653251324210b2767683728353828632613250322130))).map Grid.toRows)
private def box12112_29_gram223_run0 : Option (Grid 12) := box12112_29_gram223_run0Rows.map Grid.ofRows
private theorem box12112_29_gram223_run0_eq : (box12112_29_gram222_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b4324251431054baa3b5a385b372b532405154baa8b5a285b263b372b832b532b263b372b263b372b263b1635163b372653251324210b2767683728353828632613250322130)) = box12112_29_gram223_run0 := by decide +kernel

private def box12112_29_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram223_run0.bind (run row12112Orientation.signs 18 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b43242514310))).map Grid.toRows)
private def box12112_29_gram223_run32 : Option (Grid 12) := box12112_29_gram223_run32Rows.map Grid.ofRows
private theorem box12112_29_gram223_run32_eq : (box12112_29_gram223_run0.bind (run row12112Orientation.signs 18 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b43242514310)) = box12112_29_gram223_run32 := by decide +kernel

private theorem box12112_29_gram223_run : box12112_29_gram222_left.bind (run row12112Orientation.signs 50 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b4324251431054baa3b5a385b372b532405154baa8b5a285b263b372b832b532b263b372b263b372b263b1635163b372653251324210b2767683728353828632613250322130) = box12112_29_gram223_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b4324251431054baa3b5a385b372b532405154baa8b5a285b263b372b832b532b263b372b263b372b263b1635163b372653251324210b2767683728353828632613250322130 box12112_29_gram223_run0_eq (box12112_29_gram223_run32_eq)

def box12112_29_gram223 : Tree 12 := .close 50 0xb1a4b432b132a132a3414231431043b2b372a1524251405154bab263a253b4324251431054baa3b5a385b372b532405154baa8b5a285b263b372b832b532b263b372b263b372b263b1635163b372653251324210b2767683728353828632613250322130
private theorem box12112_29_gram223_checked : box12112_29_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram222_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram223_run (by decide +kernel)

private def box12112_29_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram222_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132b263b372b263b372a721b263b163b372a251a194b263b37291729286b263b372863286738073b263b372763271327032b2767283506276326532513260322130))).map Grid.toRows)
private def box12112_29_gram224_run0 : Option (Grid 12) := box12112_29_gram224_run0Rows.map Grid.ofRows
private theorem box12112_29_gram224_run0_eq : (box12112_29_gram222_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132b263b372b263b372a721b263b163b372a251a194b263b37291729286b263b372863286738073b263b372763271327032b2767283506276326532513260322130)) = box12112_29_gram224_run0 := by decide +kernel

private def box12112_29_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram224_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132))).map Grid.toRows)
private def box12112_29_gram224_run32 : Option (Grid 12) := box12112_29_gram224_run32Rows.map Grid.ofRows
private theorem box12112_29_gram224_run32_eq : (box12112_29_gram224_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132)) = box12112_29_gram224_run32 := by decide +kernel

private def box12112_29_gram224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram224_run32.bind (run row12112Orientation.signs 3 0x51baa1b7b1a5))).map Grid.toRows)
private def box12112_29_gram224_run64 : Option (Grid 12) := box12112_29_gram224_run64Rows.map Grid.ofRows
private theorem box12112_29_gram224_run64_eq : (box12112_29_gram224_run32.bind (run row12112Orientation.signs 3 0x51baa1b7b1a5)) = box12112_29_gram224_run64 := by decide +kernel

private theorem box12112_29_gram224_run : box12112_29_gram222_right.bind (run row12112Orientation.signs 67 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132b263b372b263b372a721b263b163b372a251a194b263b37291729286b263b372863286738073b263b372763271327032b2767283506276326532513260322130) = box12112_29_gram224_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132b263b372b263b372a721b263b163b372a251a194b263b37291729286b263b372863286738073b263b372763271327032b2767283506276326532513260322130 box12112_29_gram224_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132 box12112_29_gram224_run32_eq (box12112_29_gram224_run64_eq))

def box12112_29_gram224 : Tree 12 := .close 67 0x51baa1b7b1a5a152b532a2b1a251a721b321a15051baa0b8a8b5b1a5b532b132b032a25151bab1a5b563b263b372b832b532b132a05151baa0b7b1a5b563b263b063b372b132b263b372b263b372a721b263b163b372a251a194b263b37291729286b263b372863286738073b263b372763271327032b2767283506276326532513260322130
private theorem box12112_29_gram224_checked : box12112_29_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram224_run (by decide +kernel)

def box12112_29_gram222 : Tree 12 := .split 3 0x728350828652 2 3 (35376218787846) box12112_29_gram223 box12112_29_gram224
private theorem box12112_29_gram222_checked : box12112_29_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram222_run box12112_29_gram222_left_eq box12112_29_gram222_right_eq box12112_29_gram223_checked box12112_29_gram224_checked

def box12112_29_gram212 : Tree 12 := .split 1 0x8673 2 8 (-153078703905424) box12112_29_gram213 box12112_29_gram222
theorem box12112_29_gram212_checked : box12112_29_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram212_run box12112_29_gram212_left_eq box12112_29_gram212_right_eq box12112_29_gram213_checked box12112_29_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
