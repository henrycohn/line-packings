module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_14_gram96_run : box11663_14_gram95_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram95_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram95_left

private def box11663_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram95_left 0 0 8 11 (-93654743833776) false).map Grid.toRows)
private def box11663_14_gram96_left : Option (Grid 12) := box11663_14_gram96_leftRows.map Grid.ofRows
private theorem box11663_14_gram96_left_eq : splitChild? row11663Orientation.signs box11663_14_gram95_left 0 0 8 11 (-93654743833776) false = box11663_14_gram96_left := by decide +kernel

private def box11663_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram95_left 0 0 8 11 (-93654743833776) true).map Grid.toRows)
private def box11663_14_gram96_right : Option (Grid 12) := box11663_14_gram96_rightRows.map Grid.ofRows
private theorem box11663_14_gram96_right_eq : splitChild? row11663Orientation.signs box11663_14_gram95_left 0 0 8 11 (-93654743833776) true = box11663_14_gram96_right := by decide +kernel

private def box11663_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram96_left.bind (run row11663Orientation.signs 4 0x96b8a3b893b860b8))).map Grid.toRows)
private def box11663_14_gram97_run0 : Option (Grid 12) := box11663_14_gram97_run0Rows.map Grid.ofRows
private theorem box11663_14_gram97_run0_eq : (box11663_14_gram96_left.bind (run row11663Orientation.signs 4 0x96b8a3b893b860b8)) = box11663_14_gram97_run0 := by decide +kernel

private theorem box11663_14_gram97_run : box11663_14_gram96_left.bind (run row11663Orientation.signs 4 0x96b8a3b893b860b8) = box11663_14_gram97_run0 :=
  box11663_14_gram97_run0_eq

private def box11663_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram97_run0 0 0 0 11 (124201326705931) false).map Grid.toRows)
private def box11663_14_gram97_left : Option (Grid 12) := box11663_14_gram97_leftRows.map Grid.ofRows
private theorem box11663_14_gram97_left_eq : splitChild? row11663Orientation.signs box11663_14_gram97_run0 0 0 0 11 (124201326705931) false = box11663_14_gram97_left := by decide +kernel

private def box11663_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram97_run0 0 0 0 11 (124201326705931) true).map Grid.toRows)
private def box11663_14_gram97_right : Option (Grid 12) := box11663_14_gram97_rightRows.map Grid.ofRows
private theorem box11663_14_gram97_right_eq : splitChild? row11663Orientation.signs box11663_14_gram97_run0 0 0 0 11 (124201326705931) true = box11663_14_gram97_right := by decide +kernel

private def box11663_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram97_left.bind (run row11663Orientation.signs 17 0x41b991b8b4988491b481843181b991b89130813090b880b681b3603232b0b260b130))).map Grid.toRows)
private def box11663_14_gram98_run0 : Option (Grid 12) := box11663_14_gram98_run0Rows.map Grid.ofRows
private theorem box11663_14_gram98_run0_eq : (box11663_14_gram97_left.bind (run row11663Orientation.signs 17 0x41b991b8b4988491b481843181b991b89130813090b880b681b3603232b0b260b130)) = box11663_14_gram98_run0 := by decide +kernel

private theorem box11663_14_gram98_run : box11663_14_gram97_left.bind (run row11663Orientation.signs 17 0x41b991b8b4988491b481843181b991b89130813090b880b681b3603232b0b260b130) = box11663_14_gram98_run0 :=
  box11663_14_gram98_run0_eq

def box11663_14_gram98 : Tree 12 := .close 17 0x41b991b8b4988491b481843181b991b89130813090b880b681b3603232b0b260b130
private theorem box11663_14_gram98_checked : box11663_14_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram98_run (by decide +kernel)

private def box11663_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram97_right.bind (run row11663Orientation.signs 32 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a0839083823140319321432193802130a0b890b892b680b642a5a2832183a07360324381843182b032b0b280b2609130813090b860b882b680b681b370b3603232b0b230b130))).map Grid.toRows)
private def box11663_14_gram99_run0 : Option (Grid 12) := box11663_14_gram99_run0Rows.map Grid.ofRows
private theorem box11663_14_gram99_run0_eq : (box11663_14_gram97_right.bind (run row11663Orientation.signs 32 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a0839083823140319321432193802130a0b890b892b680b642a5a2832183a07360324381843182b032b0b280b2609130813090b860b882b680b681b370b3603232b0b230b130)) = box11663_14_gram99_run0 := by decide +kernel

private def box11663_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram99_run0.bind (run row11663Orientation.signs 32 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a08390838231))).map Grid.toRows)
private def box11663_14_gram99_run32 : Option (Grid 12) := box11663_14_gram99_run32Rows.map Grid.ofRows
private theorem box11663_14_gram99_run32_eq : (box11663_14_gram99_run0.bind (run row11663Orientation.signs 32 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a08390838231)) = box11663_14_gram99_run32 := by decide +kernel

private def box11663_14_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram99_run32.bind (run row11663Orientation.signs 3 0x846084206420))).map Grid.toRows)
private def box11663_14_gram99_run64 : Option (Grid 12) := box11663_14_gram99_run64Rows.map Grid.ofRows
private theorem box11663_14_gram99_run64_eq : (box11663_14_gram99_run32.bind (run row11663Orientation.signs 3 0x846084206420)) = box11663_14_gram99_run64 := by decide +kernel

private theorem box11663_14_gram99_run : box11663_14_gram97_right.bind (run row11663Orientation.signs 67 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a0839083823140319321432193802130a0b890b892b680b642a5a2832183a07360324381843182b032b0b280b2609130813090b860b882b680b681b370b3603232b0b230b130) = box11663_14_gram99_run64 :=
  run_from_eq row11663Orientation.signs 32 35 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a0839083823140319321432193802130a0b890b892b680b642a5a2832183a07360324381843182b032b0b280b2609130813090b860b882b680b681b370b3603232b0b230b130 box11663_14_gram99_run0_eq (run_from_eq row11663Orientation.signs 32 3 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a08390838231 box11663_14_gram99_run32_eq (box11663_14_gram99_run64_eq))

def box11663_14_gram99 : Tree 12 := .close 67 0x84608420642084b980b942a5a254649342934093a28392439043a452823140319321432132b0a4909380b4302130632042103210609892b6b28642934093a283a0839083823140319321432193802130a0b890b892b680b642a5a2832183a07360324381843182b032b0b280b2609130813090b860b882b680b681b370b3603232b0b230b130
private theorem box11663_14_gram99_checked : box11663_14_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram99_run (by decide +kernel)

def box11663_14_gram97 : Tree 12 := .split 4 0x96b8a3b893b860b8 0 11 (124201326705931) box11663_14_gram98 box11663_14_gram99
private theorem box11663_14_gram97_checked : box11663_14_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram97_run box11663_14_gram97_left_eq box11663_14_gram97_right_eq box11663_14_gram98_checked box11663_14_gram99_checked

private def box11663_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram96_right.bind (run row11663Orientation.signs 2 0x96b893b8))).map Grid.toRows)
private def box11663_14_gram100_run0 : Option (Grid 12) := box11663_14_gram100_run0Rows.map Grid.ofRows
private theorem box11663_14_gram100_run0_eq : (box11663_14_gram96_right.bind (run row11663Orientation.signs 2 0x96b893b8)) = box11663_14_gram100_run0 := by decide +kernel

private theorem box11663_14_gram100_run : box11663_14_gram96_right.bind (run row11663Orientation.signs 2 0x96b893b8) = box11663_14_gram100_run0 :=
  box11663_14_gram100_run0_eq

private def box11663_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram100_run0 0 0 0 11 (124201326705931) false).map Grid.toRows)
private def box11663_14_gram100_left : Option (Grid 12) := box11663_14_gram100_leftRows.map Grid.ofRows
private theorem box11663_14_gram100_left_eq : splitChild? row11663Orientation.signs box11663_14_gram100_run0 0 0 0 11 (124201326705931) false = box11663_14_gram100_left := by decide +kernel

private def box11663_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram100_run0 0 0 0 11 (124201326705931) true).map Grid.toRows)
private def box11663_14_gram100_right : Option (Grid 12) := box11663_14_gram100_rightRows.map Grid.ofRows
private theorem box11663_14_gram100_right_eq : splitChild? row11663Orientation.signs box11663_14_gram100_run0 0 0 0 11 (124201326705931) true = box11663_14_gram100_right := by decide +kernel

private def box11663_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram100_left.bind (run row11663Orientation.signs 7 0x913090b691b0b26090b860b8b130))).map Grid.toRows)
private def box11663_14_gram101_run0 : Option (Grid 12) := box11663_14_gram101_run0Rows.map Grid.ofRows
private theorem box11663_14_gram101_run0_eq : (box11663_14_gram100_left.bind (run row11663Orientation.signs 7 0x913090b691b0b26090b860b8b130)) = box11663_14_gram101_run0 := by decide +kernel

private theorem box11663_14_gram101_run : box11663_14_gram100_left.bind (run row11663Orientation.signs 7 0x913090b691b0b26090b860b8b130) = box11663_14_gram101_run0 :=
  box11663_14_gram101_run0_eq

private def box11663_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram101_run0 0 0 3 11 (85200568347396) false).map Grid.toRows)
private def box11663_14_gram101_left : Option (Grid 12) := box11663_14_gram101_leftRows.map Grid.ofRows
private theorem box11663_14_gram101_left_eq : splitChild? row11663Orientation.signs box11663_14_gram101_run0 0 0 3 11 (85200568347396) false = box11663_14_gram101_left := by decide +kernel

private def box11663_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram101_run0 0 0 3 11 (85200568347396) true).map Grid.toRows)
private def box11663_14_gram101_right : Option (Grid 12) := box11663_14_gram101_rightRows.map Grid.ofRows
private theorem box11663_14_gram101_right_eq : splitChild? row11663Orientation.signs box11663_14_gram101_run0 0 0 3 11 (85200568347396) true = box11663_14_gram101_right := by decide +kernel

private def box11663_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram101_left.bind (run row11663Orientation.signs 32 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b26340314321213042104031432132b0421021b34293b2634031932121304391932132b0213091b893b692b691b6b263613232b0213063b861b8619882b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram102_run0 : Option (Grid 12) := box11663_14_gram102_run0Rows.map Grid.ofRows
private theorem box11663_14_gram102_run0_eq : (box11663_14_gram101_left.bind (run row11663Orientation.signs 32 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b26340314321213042104031432132b0421021b34293b2634031932121304391932132b0213091b893b692b691b6b263613232b0213063b861b8619882b681b3b26332b0b230b130)) = box11663_14_gram102_run0 := by decide +kernel

private def box11663_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram102_run0.bind (run row11663Orientation.signs 32 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b263403143212130))).map Grid.toRows)
private def box11663_14_gram102_run32 : Option (Grid 12) := box11663_14_gram102_run32Rows.map Grid.ofRows
private theorem box11663_14_gram102_run32_eq : (box11663_14_gram102_run0.bind (run row11663Orientation.signs 32 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b263403143212130)) = box11663_14_gram102_run32 := by decide +kernel

private def box11663_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram102_run32.bind (run row11663Orientation.signs 27 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198))).map Grid.toRows)
private def box11663_14_gram102_run64 : Option (Grid 12) := box11663_14_gram102_run64Rows.map Grid.ofRows
private theorem box11663_14_gram102_run64_eq : (box11663_14_gram102_run32.bind (run row11663Orientation.signs 27 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198)) = box11663_14_gram102_run64 := by decide +kernel

private theorem box11663_14_gram102_run : box11663_14_gram101_left.bind (run row11663Orientation.signs 91 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b26340314321213042104031432132b0421021b34293b2634031932121304391932132b0213091b893b692b691b6b263613232b0213063b861b8619882b681b3b26332b0b230b130) = box11663_14_gram102_run64 :=
  run_from_eq row11663Orientation.signs 32 59 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b26340314321213042104031432132b0421021b34293b2634031932121304391932132b0213091b893b692b691b6b263613232b0213063b861b8619882b681b3b26332b0b230b130 box11663_14_gram102_run0_eq (run_from_eq row11663Orientation.signs 32 27 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b263403143212130 box11663_14_gram102_run32_eq (box11663_14_gram102_run64_eq))

private def box11663_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram102_run64 0 0 8 11 (-82842013571265) false).map Grid.toRows)
private def box11663_14_gram102_left : Option (Grid 12) := box11663_14_gram102_leftRows.map Grid.ofRows
private theorem box11663_14_gram102_left_eq : splitChild? row11663Orientation.signs box11663_14_gram102_run64 0 0 8 11 (-82842013571265) false = box11663_14_gram102_left := by decide +kernel

private def box11663_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram102_run64 0 0 8 11 (-82842013571265) true).map Grid.toRows)
private def box11663_14_gram102_right : Option (Grid 12) := box11663_14_gram102_rightRows.map Grid.ofRows
private theorem box11663_14_gram102_right_eq : splitChild? row11663Orientation.signs box11663_14_gram102_run64 0 0 8 11 (-82842013571265) true = box11663_14_gram102_right := by decide +kernel

private def box11663_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram102_left.bind (run row11663Orientation.signs 4 0x6321216021303210))).map Grid.toRows)
private def box11663_14_gram103_run0 : Option (Grid 12) := box11663_14_gram103_run0Rows.map Grid.ofRows
private theorem box11663_14_gram103_run0_eq : (box11663_14_gram102_left.bind (run row11663Orientation.signs 4 0x6321216021303210)) = box11663_14_gram103_run0 := by decide +kernel

private theorem box11663_14_gram103_run : box11663_14_gram102_left.bind (run row11663Orientation.signs 4 0x6321216021303210) = box11663_14_gram103_run0 :=
  box11663_14_gram103_run0_eq

def box11663_14_gram103 : Tree 12 := .close 4 0x6321216021303210
private theorem box11663_14_gram103_checked : box11663_14_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram103_run (by decide +kernel)

private def box11663_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram102_right.bind (run row11663Orientation.signs 4 0x6321216021303210))).map Grid.toRows)
private def box11663_14_gram104_run0 : Option (Grid 12) := box11663_14_gram104_run0Rows.map Grid.ofRows
private theorem box11663_14_gram104_run0_eq : (box11663_14_gram102_right.bind (run row11663Orientation.signs 4 0x6321216021303210)) = box11663_14_gram104_run0 := by decide +kernel

private theorem box11663_14_gram104_run : box11663_14_gram102_right.bind (run row11663Orientation.signs 4 0x6321216021303210) = box11663_14_gram104_run0 :=
  box11663_14_gram104_run0_eq

def box11663_14_gram104 : Tree 12 := .close 4 0x6321216021303210
private theorem box11663_14_gram104_checked : box11663_14_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram104_run (by decide +kernel)

def box11663_14_gram102 : Tree 12 := .split 91 0x61b991b6216361326031632161b9619891b68143813261324361213084b9619891b68143643281326132436132b0b430421084b96198b2638143643291328132613260329231403193214321b430421084b964b992b682b3429340314321b4302130421040314321402132b04210b26340314321213042104031432132b0421021b34293b2634031932121304391932132b0213091b893b692b691b6b263613232b0213063b861b8619882b681b3b26332b0b230b130 8 11 (-82842013571265) box11663_14_gram103 box11663_14_gram104
private theorem box11663_14_gram102_checked : box11663_14_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram102_run box11663_14_gram102_left_eq box11663_14_gram102_right_eq box11663_14_gram103_checked box11663_14_gram104_checked

private def box11663_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram101_right.bind (run row11663Orientation.signs 16 0xb28682b0b28682b06198b28682b091b891b6b28682b0619881b361b3b263b130))).map Grid.toRows)
private def box11663_14_gram105_run0 : Option (Grid 12) := box11663_14_gram105_run0Rows.map Grid.ofRows
private theorem box11663_14_gram105_run0_eq : (box11663_14_gram101_right.bind (run row11663Orientation.signs 16 0xb28682b0b28682b06198b28682b091b891b6b28682b0619881b361b3b263b130)) = box11663_14_gram105_run0 := by decide +kernel

private theorem box11663_14_gram105_run : box11663_14_gram101_right.bind (run row11663Orientation.signs 16 0xb28682b0b28682b06198b28682b091b891b6b28682b0619881b361b3b263b130) = box11663_14_gram105_run0 :=
  box11663_14_gram105_run0_eq

private def box11663_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram105_run0 0 0 8 11 (-82842013571265) false).map Grid.toRows)
private def box11663_14_gram105_left : Option (Grid 12) := box11663_14_gram105_leftRows.map Grid.ofRows
private theorem box11663_14_gram105_left_eq : splitChild? row11663Orientation.signs box11663_14_gram105_run0 0 0 8 11 (-82842013571265) false = box11663_14_gram105_left := by decide +kernel

private def box11663_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram105_run0 0 0 8 11 (-82842013571265) true).map Grid.toRows)
private def box11663_14_gram105_right : Option (Grid 12) := box11663_14_gram105_rightRows.map Grid.ofRows
private theorem box11663_14_gram105_right_eq : splitChild? row11663Orientation.signs box11663_14_gram105_run0 0 0 8 11 (-82842013571265) true = box11663_14_gram105_right := by decide +kernel

private def box11663_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram105_left.bind (run row11663Orientation.signs 3 0x81b991b881b3))).map Grid.toRows)
private def box11663_14_gram106_run0 : Option (Grid 12) := box11663_14_gram106_run0Rows.map Grid.ofRows
private theorem box11663_14_gram106_run0_eq : (box11663_14_gram105_left.bind (run row11663Orientation.signs 3 0x81b991b881b3)) = box11663_14_gram106_run0 := by decide +kernel

private theorem box11663_14_gram106_run : box11663_14_gram105_left.bind (run row11663Orientation.signs 3 0x81b991b881b3) = box11663_14_gram106_run0 :=
  box11663_14_gram106_run0_eq

def box11663_14_gram106 : Tree 12 := .close 3 0x81b991b881b3
private theorem box11663_14_gram106_checked : box11663_14_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram106_run (by decide +kernel)

private def box11663_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram105_right.bind (run row11663Orientation.signs 32 0x2160213032106198609891b690b680b6b1832163613260329031803160319321632132b02130321081b961b993b893b692b691b6b2632163613232b0213061b996b863b891b8b28682b032b0))).map Grid.toRows)
private def box11663_14_gram107_run0 : Option (Grid 12) := box11663_14_gram107_run0Rows.map Grid.ofRows
private theorem box11663_14_gram107_run0_eq : (box11663_14_gram105_right.bind (run row11663Orientation.signs 32 0x2160213032106198609891b690b680b6b1832163613260329031803160319321632132b02130321081b961b993b893b692b691b6b2632163613232b0213061b996b863b891b8b28682b032b0)) = box11663_14_gram107_run0 := by decide +kernel

private def box11663_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram107_run0.bind (run row11663Orientation.signs 6 0x2160213032106198609891b6))).map Grid.toRows)
private def box11663_14_gram107_run32 : Option (Grid 12) := box11663_14_gram107_run32Rows.map Grid.ofRows
private theorem box11663_14_gram107_run32_eq : (box11663_14_gram107_run0.bind (run row11663Orientation.signs 6 0x2160213032106198609891b6)) = box11663_14_gram107_run32 := by decide +kernel

private theorem box11663_14_gram107_run : box11663_14_gram105_right.bind (run row11663Orientation.signs 38 0x2160213032106198609891b690b680b6b1832163613260329031803160319321632132b02130321081b961b993b893b692b691b6b2632163613232b0213061b996b863b891b8b28682b032b0) = box11663_14_gram107_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x2160213032106198609891b690b680b6b1832163613260329031803160319321632132b02130321081b961b993b893b692b691b6b2632163613232b0213061b996b863b891b8b28682b032b0 box11663_14_gram107_run0_eq (box11663_14_gram107_run32_eq)

def box11663_14_gram107 : Tree 12 := .close 38 0x2160213032106198609891b690b680b6b1832163613260329031803160319321632132b02130321081b961b993b893b692b691b6b2632163613232b0213061b996b863b891b8b28682b032b0
private theorem box11663_14_gram107_checked : box11663_14_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram107_run (by decide +kernel)

def box11663_14_gram105 : Tree 12 := .split 16 0xb28682b0b28682b06198b28682b091b891b6b28682b0619881b361b3b263b130 8 11 (-82842013571265) box11663_14_gram106 box11663_14_gram107
private theorem box11663_14_gram105_checked : box11663_14_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram105_run box11663_14_gram105_left_eq box11663_14_gram105_right_eq box11663_14_gram106_checked box11663_14_gram107_checked

def box11663_14_gram101 : Tree 12 := .split 7 0x913090b691b0b26090b860b8b130 3 11 (85200568347396) box11663_14_gram102 box11663_14_gram105
private theorem box11663_14_gram101_checked : box11663_14_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram101_run box11663_14_gram101_left_eq box11663_14_gram101_right_eq box11663_14_gram102_checked box11663_14_gram105_checked

private def box11663_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram100_right.bind (run row11663Orientation.signs 32 0x43919321213091b892b6b286813282b032b0213091b6b28682b032b061b86198b28691328132613282b032b0b28682b08130213080b6b263603232b0b26060b892b682b681b361b3b230b130))).map Grid.toRows)
private def box11663_14_gram108_run0 : Option (Grid 12) := box11663_14_gram108_run0Rows.map Grid.ofRows
private theorem box11663_14_gram108_run0_eq : (box11663_14_gram100_right.bind (run row11663Orientation.signs 32 0x43919321213091b892b6b286813282b032b0213091b6b28682b032b061b86198b28691328132613282b032b0b28682b08130213080b6b263603232b0b26060b892b682b681b361b3b230b130)) = box11663_14_gram108_run0 := by decide +kernel

private def box11663_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram108_run0.bind (run row11663Orientation.signs 6 0x43919321213091b892b6b286))).map Grid.toRows)
private def box11663_14_gram108_run32 : Option (Grid 12) := box11663_14_gram108_run32Rows.map Grid.ofRows
private theorem box11663_14_gram108_run32_eq : (box11663_14_gram108_run0.bind (run row11663Orientation.signs 6 0x43919321213091b892b6b286)) = box11663_14_gram108_run32 := by decide +kernel

private theorem box11663_14_gram108_run : box11663_14_gram100_right.bind (run row11663Orientation.signs 38 0x43919321213091b892b6b286813282b032b0213091b6b28682b032b061b86198b28691328132613282b032b0b28682b08130213080b6b263603232b0b26060b892b682b681b361b3b230b130) = box11663_14_gram108_run32 :=
  run_from_eq row11663Orientation.signs 32 6 0x43919321213091b892b6b286813282b032b0213091b6b28682b032b061b86198b28691328132613282b032b0b28682b08130213080b6b263603232b0b26060b892b682b681b361b3b230b130 box11663_14_gram108_run0_eq (box11663_14_gram108_run32_eq)

private def box11663_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram108_run32 0 0 3 11 (85200568347396) false).map Grid.toRows)
private def box11663_14_gram108_left : Option (Grid 12) := box11663_14_gram108_leftRows.map Grid.ofRows
private theorem box11663_14_gram108_left_eq : splitChild? row11663Orientation.signs box11663_14_gram108_run32 0 0 3 11 (85200568347396) false = box11663_14_gram108_left := by decide +kernel

private def box11663_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram108_run32 0 0 3 11 (85200568347396) true).map Grid.toRows)
private def box11663_14_gram108_right : Option (Grid 12) := box11663_14_gram108_rightRows.map Grid.ofRows
private theorem box11663_14_gram108_right_eq : splitChild? row11663Orientation.signs box11663_14_gram108_run32 0 0 3 11 (85200568347396) true = box11663_14_gram108_right := by decide +kernel

private def box11663_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram108_left.bind (run row11663Orientation.signs 29 0x9321213021b993b892b891b892b382b3b28393b2b832b132932132b0b230213092b892b682b682b3b2832183813232b0b280b23082b632b0b230))).map Grid.toRows)
private def box11663_14_gram109_run0 : Option (Grid 12) := box11663_14_gram109_run0Rows.map Grid.ofRows
private theorem box11663_14_gram109_run0_eq : (box11663_14_gram108_left.bind (run row11663Orientation.signs 29 0x9321213021b993b892b891b892b382b3b28393b2b832b132932132b0b230213092b892b682b682b3b2832183813232b0b280b23082b632b0b230)) = box11663_14_gram109_run0 := by decide +kernel

private theorem box11663_14_gram109_run : box11663_14_gram108_left.bind (run row11663Orientation.signs 29 0x9321213021b993b892b891b892b382b3b28393b2b832b132932132b0b230213092b892b682b682b3b2832183813232b0b280b23082b632b0b230) = box11663_14_gram109_run0 :=
  box11663_14_gram109_run0_eq

def box11663_14_gram109 : Tree 12 := .close 29 0x9321213021b993b892b891b892b382b3b28393b2b832b132932132b0b230213092b892b682b682b3b2832183813232b0b280b23082b632b0b230
private theorem box11663_14_gram109_checked : box11663_14_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram109_run (by decide +kernel)

private def box11663_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram108_right.bind (run row11663Orientation.signs 4 0xa073a3b870b3b130))).map Grid.toRows)
private def box11663_14_gram110_run0 : Option (Grid 12) := box11663_14_gram110_run0Rows.map Grid.ofRows
private theorem box11663_14_gram110_run0_eq : (box11663_14_gram108_right.bind (run row11663Orientation.signs 4 0xa073a3b870b3b130)) = box11663_14_gram110_run0 := by decide +kernel

private theorem box11663_14_gram110_run : box11663_14_gram108_right.bind (run row11663Orientation.signs 4 0xa073a3b870b3b130) = box11663_14_gram110_run0 :=
  box11663_14_gram110_run0_eq

private def box11663_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram110_run0 0 0 8 11 (-82842013571265) false).map Grid.toRows)
private def box11663_14_gram110_left : Option (Grid 12) := box11663_14_gram110_leftRows.map Grid.ofRows
private theorem box11663_14_gram110_left_eq : splitChild? row11663Orientation.signs box11663_14_gram110_run0 0 0 8 11 (-82842013571265) false = box11663_14_gram110_left := by decide +kernel

private def box11663_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram110_run0 0 0 8 11 (-82842013571265) true).map Grid.toRows)
private def box11663_14_gram110_right : Option (Grid 12) := box11663_14_gram110_rightRows.map Grid.ofRows
private theorem box11663_14_gram110_right_eq : splitChild? row11663Orientation.signs box11663_14_gram110_run0 0 0 8 11 (-82842013571265) true = box11663_14_gram110_right := by decide +kernel

private def box11663_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram110_left.bind (run row11663Orientation.signs 32 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b840939341903140319321432132b02130421091b8a0b890b893b692b680b642932183b263813260324361403132b09380b28064b996b893b863b861b890b892b682b680b6b286))).map Grid.toRows)
private def box11663_14_gram111_run0 : Option (Grid 12) := box11663_14_gram111_run0Rows.map Grid.ofRows
private theorem box11663_14_gram111_run0_eq : (box11663_14_gram110_left.bind (run row11663Orientation.signs 32 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b840939341903140319321432132b02130421091b8a0b890b893b692b680b642932183b263813260324361403132b09380b28064b996b893b863b861b890b892b682b680b6b286)) = box11663_14_gram111_run0 := by decide +kernel

private def box11663_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram111_run0.bind (run row11663Orientation.signs 24 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b8409393419031))).map Grid.toRows)
private def box11663_14_gram111_run32 : Option (Grid 12) := box11663_14_gram111_run32Rows.map Grid.ofRows
private theorem box11663_14_gram111_run32_eq : (box11663_14_gram111_run0.bind (run row11663Orientation.signs 24 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b8409393419031)) = box11663_14_gram111_run32 := by decide +kernel

private theorem box11663_14_gram111_run : box11663_14_gram110_left.bind (run row11663Orientation.signs 56 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b840939341903140319321432132b02130421091b8a0b890b893b692b680b642932183b263813260324361403132b09380b28064b996b893b863b861b890b892b682b680b6b286) = box11663_14_gram111_run32 :=
  run_from_eq row11663Orientation.signs 32 24 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b840939341903140319321432132b02130421091b8a0b890b893b692b680b642932183b263813260324361403132b09380b28064b996b893b863b861b890b892b682b680b6b286 box11663_14_gram111_run0_eq (box11663_14_gram111_run32_eq)

def box11663_14_gram111 : Tree 12 := .close 56 0x4281843182318421218084b982b981b942a5a2934293219391328132923182319321a490b430213093b840939341903140319321432132b02130421091b8a0b890b893b692b680b642932183b263813260324361403132b09380b28064b996b893b863b861b890b892b682b680b6b286
private theorem box11663_14_gram111_checked : box11663_14_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram111_run (by decide +kernel)

private def box11663_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram110_right.bind (run row11663Orientation.signs 32 0x42a5a254a493a293429393624361923193212130649361932193932132b0213093b893b692b6b2636132436132b064b996b863b861b8a387b28687b382b387b032b0))).map Grid.toRows)
private def box11663_14_gram112_run0 : Option (Grid 12) := box11663_14_gram112_run0Rows.map Grid.ofRows
private theorem box11663_14_gram112_run0_eq : (box11663_14_gram110_right.bind (run row11663Orientation.signs 32 0x42a5a254a493a293429393624361923193212130649361932193932132b0213093b893b692b6b2636132436132b064b996b863b861b8a387b28687b382b387b032b0)) = box11663_14_gram112_run0 := by decide +kernel

private def box11663_14_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram112_run0.bind (run row11663Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11663_14_gram112_run32 : Option (Grid 12) := box11663_14_gram112_run32Rows.map Grid.ofRows
private theorem box11663_14_gram112_run32_eq : (box11663_14_gram112_run0.bind (run row11663Orientation.signs 1 0x42a5)) = box11663_14_gram112_run32 := by decide +kernel

private theorem box11663_14_gram112_run : box11663_14_gram110_right.bind (run row11663Orientation.signs 33 0x42a5a254a493a293429393624361923193212130649361932193932132b0213093b893b692b6b2636132436132b064b996b863b861b8a387b28687b382b387b032b0) = box11663_14_gram112_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x42a5a254a493a293429393624361923193212130649361932193932132b0213093b893b692b6b2636132436132b064b996b863b861b8a387b28687b382b387b032b0 box11663_14_gram112_run0_eq (box11663_14_gram112_run32_eq)

def box11663_14_gram112 : Tree 12 := .close 33 0x42a5a254a493a293429393624361923193212130649361932193932132b0213093b893b692b6b2636132436132b064b996b863b861b8a387b28687b382b387b032b0
private theorem box11663_14_gram112_checked : box11663_14_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram112_run (by decide +kernel)

def box11663_14_gram110 : Tree 12 := .split 4 0xa073a3b870b3b130 8 11 (-82842013571265) box11663_14_gram111 box11663_14_gram112
private theorem box11663_14_gram110_checked : box11663_14_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram110_run box11663_14_gram110_left_eq box11663_14_gram110_right_eq box11663_14_gram111_checked box11663_14_gram112_checked

def box11663_14_gram108 : Tree 12 := .split 38 0x43919321213091b892b6b286813282b032b0213091b6b28682b032b061b86198b28691328132613282b032b0b28682b08130213080b6b263603232b0b26060b892b682b681b361b3b230b130 3 11 (85200568347396) box11663_14_gram109 box11663_14_gram110
private theorem box11663_14_gram108_checked : box11663_14_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram108_run box11663_14_gram108_left_eq box11663_14_gram108_right_eq box11663_14_gram109_checked box11663_14_gram110_checked

def box11663_14_gram100 : Tree 12 := .split 2 0x96b893b8 0 11 (124201326705931) box11663_14_gram101 box11663_14_gram108
private theorem box11663_14_gram100_checked : box11663_14_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram100_run box11663_14_gram100_left_eq box11663_14_gram100_right_eq box11663_14_gram101_checked box11663_14_gram108_checked

def box11663_14_gram96 : Tree 12 := .split 0 0x0 8 11 (-93654743833776) box11663_14_gram97 box11663_14_gram100
theorem box11663_14_gram96_checked : box11663_14_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram96_run box11663_14_gram96_left_eq box11663_14_gram96_right_eq box11663_14_gram97_checked box11663_14_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
