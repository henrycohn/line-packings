module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

/-! # Gram checks for row 11663 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram28_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263))).map Grid.toRows)
private def box11663_1_gram88_run0 : Option (Grid 12) := box11663_1_gram88_run0Rows.map Grid.ofRows
private theorem box11663_1_gram88_run0_eq : (box11663_1_gram28_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263)) = box11663_1_gram88_run0 := by decide +kernel

private theorem box11663_1_gram88_run : box11663_1_gram28_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263) = box11663_1_gram88_run0 :=
  box11663_1_gram88_run0_eq

private def box11663_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram88_run0 0 0 0 11 (126506814609015) false).map Grid.toRows)
private def box11663_1_gram88_left : Option (Grid 12) := box11663_1_gram88_leftRows.map Grid.ofRows
private theorem box11663_1_gram88_left_eq : splitChild? row11663Orientation.signs box11663_1_gram88_run0 0 0 0 11 (126506814609015) false = box11663_1_gram88_left := by decide +kernel

private def box11663_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram88_run0 0 0 0 11 (126506814609015) true).map Grid.toRows)
private def box11663_1_gram88_right : Option (Grid 12) := box11663_1_gram88_rightRows.map Grid.ofRows
private theorem box11663_1_gram88_right_eq : splitChild? row11663Orientation.signs box11663_1_gram88_run0 0 0 0 11 (126506814609015) true = box11663_1_gram88_right := by decide +kernel

private def box11663_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram88_left.bind (run row11663Orientation.signs 4 0x609890b696b8b830))).map Grid.toRows)
private def box11663_1_gram89_run0 : Option (Grid 12) := box11663_1_gram89_run0Rows.map Grid.ofRows
private theorem box11663_1_gram89_run0_eq : (box11663_1_gram88_left.bind (run row11663Orientation.signs 4 0x609890b696b8b830)) = box11663_1_gram89_run0 := by decide +kernel

private theorem box11663_1_gram89_run : box11663_1_gram88_left.bind (run row11663Orientation.signs 4 0x609890b696b8b830) = box11663_1_gram89_run0 :=
  box11663_1_gram89_run0_eq

private def box11663_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram89_run0 0 0 8 11 (-64436067047013) false).map Grid.toRows)
private def box11663_1_gram89_left : Option (Grid 12) := box11663_1_gram89_leftRows.map Grid.ofRows
private theorem box11663_1_gram89_left_eq : splitChild? row11663Orientation.signs box11663_1_gram89_run0 0 0 8 11 (-64436067047013) false = box11663_1_gram89_left := by decide +kernel

private def box11663_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram89_run0 0 0 8 11 (-64436067047013) true).map Grid.toRows)
private def box11663_1_gram89_right : Option (Grid 12) := box11663_1_gram89_rightRows.map Grid.ofRows
private theorem box11663_1_gram89_right_eq : splitChild? row11663Orientation.signs box11663_1_gram89_run0 0 0 8 11 (-64436067047013) true = box11663_1_gram89_right := by decide +kernel

private def box11663_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram89_left.bind (run row11663Orientation.signs 11 0xa183603281703260b830a3b882b690b670b3b083b380))).map Grid.toRows)
private def box11663_1_gram90_run0 : Option (Grid 12) := box11663_1_gram90_run0Rows.map Grid.ofRows
private theorem box11663_1_gram90_run0_eq : (box11663_1_gram89_left.bind (run row11663Orientation.signs 11 0xa183603281703260b830a3b882b690b670b3b083b380)) = box11663_1_gram90_run0 := by decide +kernel

private theorem box11663_1_gram90_run : box11663_1_gram89_left.bind (run row11663Orientation.signs 11 0xa183603281703260b830a3b882b690b670b3b083b380) = box11663_1_gram90_run0 :=
  box11663_1_gram90_run0_eq

private def box11663_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram90_run0 0 0 3 11 (133559492838033) false).map Grid.toRows)
private def box11663_1_gram90_left : Option (Grid 12) := box11663_1_gram90_leftRows.map Grid.ofRows
private theorem box11663_1_gram90_left_eq : splitChild? row11663Orientation.signs box11663_1_gram90_run0 0 0 3 11 (133559492838033) false = box11663_1_gram90_left := by decide +kernel

private def box11663_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram90_run0 0 0 3 11 (133559492838033) true).map Grid.toRows)
private def box11663_1_gram90_right : Option (Grid 12) := box11663_1_gram90_rightRows.map Grid.ofRows
private theorem box11663_1_gram90_right_eq : splitChild? row11663Orientation.signs box11663_1_gram90_run0 0 0 3 11 (133559492838033) true = box11663_1_gram90_right := by decide +kernel

private def box11663_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram90_left.bind (run row11663Orientation.signs 32 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b06170b28682b0b28682b0b286a18382b096b8a3b8b286718382b0b830873090b8619870838073b2637263326091ba60b887b376b391b381b380b370b3ba73b130))).map Grid.toRows)
private def box11663_1_gram91_run0 : Option (Grid 12) := box11663_1_gram91_run0Rows.map Grid.ofRows
private theorem box11663_1_gram91_run0_eq : (box11663_1_gram90_left.bind (run row11663Orientation.signs 32 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b06170b28682b0b28682b0b286a18382b096b8a3b8b286718382b0b830873090b8619870838073b2637263326091ba60b887b376b391b381b380b370b3ba73b130)) = box11663_1_gram91_run0 := by decide +kernel

private def box11663_1_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram91_run0.bind (run row11663Orientation.signs 32 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b0))).map Grid.toRows)
private def box11663_1_gram91_run32 : Option (Grid 12) := box11663_1_gram91_run32Rows.map Grid.ofRows
private theorem box11663_1_gram91_run32_eq : (box11663_1_gram91_run0.bind (run row11663Orientation.signs 32 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b0)) = box11663_1_gram91_run32 := by decide +kernel

private def box11663_1_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram91_run32.bind (run row11663Orientation.signs 4 0x91b6b286519472b3))).map Grid.toRows)
private def box11663_1_gram91_run64 : Option (Grid 12) := box11663_1_gram91_run64Rows.map Grid.ofRows
private theorem box11663_1_gram91_run64_eq : (box11663_1_gram91_run32.bind (run row11663Orientation.signs 4 0x91b6b286519472b3)) = box11663_1_gram91_run64 := by decide +kernel

private theorem box11663_1_gram91_run : box11663_1_gram90_left.bind (run row11663Orientation.signs 68 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b06170b28682b0b28682b0b286a18382b096b8a3b8b286718382b0b830873090b8619870838073b2637263326091ba60b887b376b391b381b380b370b3ba73b130) = box11663_1_gram91_run64 :=
  run_from_eq row11663Orientation.signs 32 36 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b06170b28682b0b28682b0b286a18382b096b8a3b8b286718382b0b830873090b8619870838073b2637263326091ba60b887b376b391b381b380b370b3ba73b130 box11663_1_gram91_run0_eq (run_from_eq row11663Orientation.signs 32 4 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b0 box11663_1_gram91_run32_eq (box11663_1_gram91_run64_eq))

private def box11663_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram91_run64 0 0 8 11 (-86408670904934) false).map Grid.toRows)
private def box11663_1_gram91_left : Option (Grid 12) := box11663_1_gram91_leftRows.map Grid.ofRows
private theorem box11663_1_gram91_left_eq : splitChild? row11663Orientation.signs box11663_1_gram91_run64 0 0 8 11 (-86408670904934) false = box11663_1_gram91_left := by decide +kernel

private def box11663_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram91_run64 0 0 8 11 (-86408670904934) true).map Grid.toRows)
private def box11663_1_gram91_right : Option (Grid 12) := box11663_1_gram91_rightRows.map Grid.ofRows
private theorem box11663_1_gram91_right_eq : splitChild? row11663Orientation.signs box11663_1_gram91_run64 0 0 8 11 (-86408670904934) true = box11663_1_gram91_right := by decide +kernel

private def box11663_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram91_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram92_run0 : Option (Grid 12) := box11663_1_gram92_run0Rows.map Grid.ofRows
private theorem box11663_1_gram92_run0_eq : (box11663_1_gram91_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram92_run0 := by decide +kernel

private theorem box11663_1_gram92_run : box11663_1_gram91_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram92_run0 :=
  box11663_1_gram92_run0_eq

def box11663_1_gram92 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram92_checked : box11663_1_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram91_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram92_run (by decide +kernel)

private def box11663_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram91_right.bind (run row11663Orientation.signs 32 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391923190317521932182b072b032b09380213064b996b8a3b892b891b890b853a7b286928642a5519442939283908321634391a2717521932182b032b0b4802130))).map Grid.toRows)
private def box11663_1_gram93_run0 : Option (Grid 12) := box11663_1_gram93_run0Rows.map Grid.ofRows
private theorem box11663_1_gram93_run0_eq : (box11663_1_gram91_right.bind (run row11663Orientation.signs 32 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391923190317521932182b072b032b09380213064b996b8a3b892b891b890b853a7b286928642a5519442939283908321634391a2717521932182b032b0b4802130)) = box11663_1_gram93_run0 := by decide +kernel

private def box11663_1_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram93_run0.bind (run row11663Orientation.signs 32 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391))).map Grid.toRows)
private def box11663_1_gram93_run32 : Option (Grid 12) := box11663_1_gram93_run32Rows.map Grid.ofRows
private theorem box11663_1_gram93_run32_eq : (box11663_1_gram93_run0.bind (run row11663Orientation.signs 32 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391)) = box11663_1_gram93_run32 := by decide +kernel

private def box11663_1_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram93_run32.bind (run row11663Orientation.signs 13 0x504242515031403121304310321053a751a721a5519442934093))).map Grid.toRows)
private def box11663_1_gram93_run64 : Option (Grid 12) := box11663_1_gram93_run64Rows.map Grid.ofRows
private theorem box11663_1_gram93_run64_eq : (box11663_1_gram93_run32.bind (run row11663Orientation.signs 13 0x504242515031403121304310321053a751a721a5519442934093)) = box11663_1_gram93_run64 := by decide +kernel

private theorem box11663_1_gram93_run : box11663_1_gram91_right.bind (run row11663Orientation.signs 77 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391923190317521932182b072b032b09380213064b996b8a3b892b891b890b853a7b286928642a5519442939283908321634391a2717521932182b032b0b4802130) = box11663_1_gram93_run64 :=
  run_from_eq row11663Orientation.signs 32 45 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391923190317521932182b072b032b09380213064b996b8a3b892b891b890b853a7b286928642a5519442939283908321634391a2717521932182b032b0b4802130 box11663_1_gram93_run0_eq (run_from_eq row11663Orientation.signs 32 13 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391 box11663_1_gram93_run32_eq (box11663_1_gram93_run64_eq))

def box11663_1_gram93 : Tree 12 := .close 77 0x504242515031403121304310321053a751a721a551944293409351635392a15295326532436153419231403175219321432132b09380617021306198609853a7b286928642a5519472b36493a293a18321639532643260324391923190317521932182b072b032b09380213064b996b8a3b892b891b890b853a7b286928642a5519442939283908321634391a2717521932182b032b0b4802130
private theorem box11663_1_gram93_checked : box11663_1_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram91_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram93_run (by decide +kernel)

def box11663_1_gram91 : Tree 12 := .split 68 0x91b6b286519472b32163403182b032b0617091b6b2866032439182b032b061706098b286928690836032932182b032b0213091b6b286928682b032b0b28682b0b286216382b032b06170b28682b0b28682b0b286a18382b096b8a3b8b286718382b0b830873090b8619870838073b2637263326091ba60b887b376b391b381b380b370b3ba73b130 8 11 (-86408670904934) box11663_1_gram92 box11663_1_gram93
private theorem box11663_1_gram91_checked : box11663_1_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram90_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram91_run box11663_1_gram91_left_eq box11663_1_gram91_right_eq box11663_1_gram92_checked box11663_1_gram93_checked

private def box11663_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram90_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram94_run0 : Option (Grid 12) := box11663_1_gram94_run0Rows.map Grid.ofRows
private theorem box11663_1_gram94_run0_eq : (box11663_1_gram90_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram94_run0 := by decide +kernel

private theorem box11663_1_gram94_run : box11663_1_gram90_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram94_run0 :=
  box11663_1_gram94_run0_eq

def box11663_1_gram94 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram94_checked : box11663_1_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram90_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram94_run (by decide +kernel)

def box11663_1_gram90 : Tree 12 := .split 11 0xa183603281703260b830a3b882b690b670b3b083b380 3 11 (133559492838033) box11663_1_gram91 box11663_1_gram94
private theorem box11663_1_gram90_checked : box11663_1_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram89_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram90_run box11663_1_gram90_left_eq box11663_1_gram90_right_eq box11663_1_gram91_checked box11663_1_gram94_checked

private def box11663_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram89_right.bind (run row11663Orientation.signs 7 0xa073706396b8a3b860b8b89696b8))).map Grid.toRows)
private def box11663_1_gram95_run0 : Option (Grid 12) := box11663_1_gram95_run0Rows.map Grid.ofRows
private theorem box11663_1_gram95_run0_eq : (box11663_1_gram89_right.bind (run row11663Orientation.signs 7 0xa073706396b8a3b860b8b89696b8)) = box11663_1_gram95_run0 := by decide +kernel

private theorem box11663_1_gram95_run : box11663_1_gram89_right.bind (run row11663Orientation.signs 7 0xa073706396b8a3b860b8b89696b8) = box11663_1_gram95_run0 :=
  box11663_1_gram95_run0_eq

private def box11663_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram95_run0 0 0 3 11 (140820659943579) false).map Grid.toRows)
private def box11663_1_gram95_left : Option (Grid 12) := box11663_1_gram95_leftRows.map Grid.ofRows
private theorem box11663_1_gram95_left_eq : splitChild? row11663Orientation.signs box11663_1_gram95_run0 0 0 3 11 (140820659943579) false = box11663_1_gram95_left := by decide +kernel

private def box11663_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram95_run0 0 0 3 11 (140820659943579) true).map Grid.toRows)
private def box11663_1_gram95_right : Option (Grid 12) := box11663_1_gram95_rightRows.map Grid.ofRows
private theorem box11663_1_gram95_right_eq : splitChild? row11663Orientation.signs box11663_1_gram95_run0 0 0 3 11 (140820659943579) true = box11663_1_gram95_right := by decide +kernel

private def box11663_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram95_left.bind (run row11663Orientation.signs 29 0x9130609890b681b3b0839083706360323260b130a6b893b8609882b690b6b89696b8609890b6b896b08390836032326096b893b8b89676b370b3))).map Grid.toRows)
private def box11663_1_gram96_run0 : Option (Grid 12) := box11663_1_gram96_run0Rows.map Grid.ofRows
private theorem box11663_1_gram96_run0_eq : (box11663_1_gram95_left.bind (run row11663Orientation.signs 29 0x9130609890b681b3b0839083706360323260b130a6b893b8609882b690b6b89696b8609890b6b896b08390836032326096b893b8b89676b370b3)) = box11663_1_gram96_run0 := by decide +kernel

private theorem box11663_1_gram96_run : box11663_1_gram95_left.bind (run row11663Orientation.signs 29 0x9130609890b681b3b0839083706360323260b130a6b893b8609882b690b6b89696b8609890b6b896b08390836032326096b893b8b89676b370b3) = box11663_1_gram96_run0 :=
  box11663_1_gram96_run0_eq

private def box11663_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram96_run0 0 0 0 11 (96450984710730) false).map Grid.toRows)
private def box11663_1_gram96_left : Option (Grid 12) := box11663_1_gram96_leftRows.map Grid.ofRows
private theorem box11663_1_gram96_left_eq : splitChild? row11663Orientation.signs box11663_1_gram96_run0 0 0 0 11 (96450984710730) false = box11663_1_gram96_left := by decide +kernel

private def box11663_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram96_run0 0 0 0 11 (96450984710730) true).map Grid.toRows)
private def box11663_1_gram96_right : Option (Grid 12) := box11663_1_gram96_rightRows.map Grid.ofRows
private theorem box11663_1_gram96_right_eq : splitChild? row11663Orientation.signs box11663_1_gram96_run0 0 0 0 11 (96450984710730) true = box11663_1_gram96_right := by decide +kernel

private def box11663_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram96_left.bind (run row11663Orientation.signs 27 0x3091934190319130931091b690b66032903132b093806170913090b86198609890b6b28681b380b370b360b3718387b082b0b260b130))).map Grid.toRows)
private def box11663_1_gram97_run0 : Option (Grid 12) := box11663_1_gram97_run0Rows.map Grid.ofRows
private theorem box11663_1_gram97_run0_eq : (box11663_1_gram96_left.bind (run row11663Orientation.signs 27 0x3091934190319130931091b690b66032903132b093806170913090b86198609890b6b28681b380b370b360b3718387b082b0b260b130)) = box11663_1_gram97_run0 := by decide +kernel

private theorem box11663_1_gram97_run : box11663_1_gram96_left.bind (run row11663Orientation.signs 27 0x3091934190319130931091b690b66032903132b093806170913090b86198609890b6b28681b380b370b360b3718387b082b0b260b130) = box11663_1_gram97_run0 :=
  box11663_1_gram97_run0_eq

def box11663_1_gram97 : Tree 12 := .close 27 0x3091934190319130931091b690b66032903132b093806170913090b86198609890b6b28681b380b370b360b3718387b082b0b260b130
private theorem box11663_1_gram97_checked : box11663_1_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram96_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram97_run (by decide +kernel)

private def box11663_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram96_right.bind (run row11663Orientation.signs 32 0x42a5a254429332b0a490a290a092a0624391903140319321938091302130a0b8609890b6b2869286a0b3a693a293ba73a39260324391903182b032b09380913090b6b2869286603282b032b0938090b860b890b6b28682b0b260))).map Grid.toRows)
private def box11663_1_gram98_run0 : Option (Grid 12) := box11663_1_gram98_run0Rows.map Grid.ofRows
private theorem box11663_1_gram98_run0_eq : (box11663_1_gram96_right.bind (run row11663Orientation.signs 32 0x42a5a254429332b0a490a290a092a0624391903140319321938091302130a0b8609890b6b2869286a0b3a693a293ba73a39260324391903182b032b09380913090b6b2869286603282b032b0938090b860b890b6b28682b0b260)) = box11663_1_gram98_run0 := by decide +kernel

private def box11663_1_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram98_run0.bind (run row11663Orientation.signs 13 0x42a5a254429332b0a490a290a092a06243919031403193219380))).map Grid.toRows)
private def box11663_1_gram98_run32 : Option (Grid 12) := box11663_1_gram98_run32Rows.map Grid.ofRows
private theorem box11663_1_gram98_run32_eq : (box11663_1_gram98_run0.bind (run row11663Orientation.signs 13 0x42a5a254429332b0a490a290a092a06243919031403193219380)) = box11663_1_gram98_run32 := by decide +kernel

private theorem box11663_1_gram98_run : box11663_1_gram96_right.bind (run row11663Orientation.signs 45 0x42a5a254429332b0a490a290a092a0624391903140319321938091302130a0b8609890b6b2869286a0b3a693a293ba73a39260324391903182b032b09380913090b6b2869286603282b032b0938090b860b890b6b28682b0b260) = box11663_1_gram98_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0x42a5a254429332b0a490a290a092a0624391903140319321938091302130a0b8609890b6b2869286a0b3a693a293ba73a39260324391903182b032b09380913090b6b2869286603282b032b0938090b860b890b6b28682b0b260 box11663_1_gram98_run0_eq (box11663_1_gram98_run32_eq)

def box11663_1_gram98 : Tree 12 := .close 45 0x42a5a254429332b0a490a290a092a0624391903140319321938091302130a0b8609890b6b2869286a0b3a693a293ba73a39260324391903182b032b09380913090b6b2869286603282b032b0938090b860b890b6b28682b0b260
private theorem box11663_1_gram98_checked : box11663_1_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram96_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram98_run (by decide +kernel)

def box11663_1_gram96 : Tree 12 := .split 29 0x9130609890b681b3b0839083706360323260b130a6b893b8609882b690b6b89696b8609890b6b896b08390836032326096b893b8b89676b370b3 0 11 (96450984710730) box11663_1_gram97 box11663_1_gram98
private theorem box11663_1_gram96_checked : box11663_1_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram96_run box11663_1_gram96_left_eq box11663_1_gram96_right_eq box11663_1_gram97_checked box11663_1_gram98_checked

private def box11663_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram95_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram99_run0 : Option (Grid 12) := box11663_1_gram99_run0Rows.map Grid.ofRows
private theorem box11663_1_gram99_run0_eq : (box11663_1_gram95_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram99_run0 := by decide +kernel

private theorem box11663_1_gram99_run : box11663_1_gram95_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram99_run0 :=
  box11663_1_gram99_run0_eq

def box11663_1_gram99 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram99_checked : box11663_1_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram99_run (by decide +kernel)

def box11663_1_gram95 : Tree 12 := .split 7 0xa073706396b8a3b860b8b89696b8 3 11 (140820659943579) box11663_1_gram96 box11663_1_gram99
private theorem box11663_1_gram95_checked : box11663_1_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram95_run box11663_1_gram95_left_eq box11663_1_gram95_right_eq box11663_1_gram96_checked box11663_1_gram99_checked

def box11663_1_gram89 : Tree 12 := .split 4 0x609890b696b8b830 8 11 (-64436067047013) box11663_1_gram90 box11663_1_gram95
private theorem box11663_1_gram89_checked : box11663_1_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram89_run box11663_1_gram89_left_eq box11663_1_gram89_right_eq box11663_1_gram90_checked box11663_1_gram95_checked

private theorem box11663_1_gram100_run : box11663_1_gram88_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram88_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram88_right

private def box11663_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram88_right 0 0 8 11 (-77206308963760) false).map Grid.toRows)
private def box11663_1_gram100_left : Option (Grid 12) := box11663_1_gram100_leftRows.map Grid.ofRows
private theorem box11663_1_gram100_left_eq : splitChild? row11663Orientation.signs box11663_1_gram88_right 0 0 8 11 (-77206308963760) false = box11663_1_gram100_left := by decide +kernel

private def box11663_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram88_right 0 0 8 11 (-77206308963760) true).map Grid.toRows)
private def box11663_1_gram100_right : Option (Grid 12) := box11663_1_gram100_rightRows.map Grid.ofRows
private theorem box11663_1_gram100_right_eq : splitChild? row11663Orientation.signs box11663_1_gram88_right 0 0 8 11 (-77206308963760) true = box11663_1_gram100_right := by decide +kernel

private def box11663_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram100_left.bind (run row11663Orientation.signs 6 0x76b3b3a7a3b882b6ba83b863))).map Grid.toRows)
private def box11663_1_gram101_run0 : Option (Grid 12) := box11663_1_gram101_run0Rows.map Grid.ofRows
private theorem box11663_1_gram101_run0_eq : (box11663_1_gram100_left.bind (run row11663Orientation.signs 6 0x76b3b3a7a3b882b6ba83b863)) = box11663_1_gram101_run0 := by decide +kernel

private theorem box11663_1_gram101_run : box11663_1_gram100_left.bind (run row11663Orientation.signs 6 0x76b3b3a7a3b882b6ba83b863) = box11663_1_gram101_run0 :=
  box11663_1_gram101_run0_eq

private def box11663_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram101_run0 0 0 0 11 (165516784780697) false).map Grid.toRows)
private def box11663_1_gram101_left : Option (Grid 12) := box11663_1_gram101_leftRows.map Grid.ofRows
private theorem box11663_1_gram101_left_eq : splitChild? row11663Orientation.signs box11663_1_gram101_run0 0 0 0 11 (165516784780697) false = box11663_1_gram101_left := by decide +kernel

private def box11663_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram101_run0 0 0 0 11 (165516784780697) true).map Grid.toRows)
private def box11663_1_gram101_right : Option (Grid 12) := box11663_1_gram101_rightRows.map Grid.ofRows
private theorem box11663_1_gram101_right_eq : splitChild? row11663Orientation.signs box11663_1_gram101_run0 0 0 0 11 (165516784780697) true = box11663_1_gram101_right := by decide +kernel

private def box11663_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram101_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0))).map Grid.toRows)
private def box11663_1_gram102_run0 : Option (Grid 12) := box11663_1_gram102_run0Rows.map Grid.ofRows
private theorem box11663_1_gram102_run0_eq : (box11663_1_gram101_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0)) = box11663_1_gram102_run0 := by decide +kernel

private theorem box11663_1_gram102_run : box11663_1_gram101_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0) = box11663_1_gram102_run0 :=
  box11663_1_gram102_run0_eq

private def box11663_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram102_run0 0 0 8 11 (-106065310053813) false).map Grid.toRows)
private def box11663_1_gram102_left : Option (Grid 12) := box11663_1_gram102_leftRows.map Grid.ofRows
private theorem box11663_1_gram102_left_eq : splitChild? row11663Orientation.signs box11663_1_gram102_run0 0 0 8 11 (-106065310053813) false = box11663_1_gram102_left := by decide +kernel

private def box11663_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram102_run0 0 0 8 11 (-106065310053813) true).map Grid.toRows)
private def box11663_1_gram102_right : Option (Grid 12) := box11663_1_gram102_rightRows.map Grid.ofRows
private theorem box11663_1_gram102_right_eq : splitChild? row11663Orientation.signs box11663_1_gram102_run0 0 0 8 11 (-106065310053813) true = box11663_1_gram102_right := by decide +kernel

private def box11663_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram102_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram103_run0 : Option (Grid 12) := box11663_1_gram103_run0Rows.map Grid.ofRows
private theorem box11663_1_gram103_run0_eq : (box11663_1_gram102_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram103_run0 := by decide +kernel

private theorem box11663_1_gram103_run : box11663_1_gram102_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram103_run0 :=
  box11663_1_gram103_run0_eq

def box11663_1_gram103 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram103_checked : box11663_1_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram103_run (by decide +kernel)

private def box11663_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram102_right.bind (run row11663Orientation.signs 32 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163603281302130321080b621636032326060b8619881306130213080b66032326091ba60b8609890b6a183609890b681b3b130609890b69083ba7396b8a3b893b8))).map Grid.toRows)
private def box11663_1_gram104_run0 : Option (Grid 12) := box11663_1_gram104_run0Rows.map Grid.ofRows
private theorem box11663_1_gram104_run0_eq : (box11663_1_gram102_right.bind (run row11663Orientation.signs 32 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163603281302130321080b621636032326060b8619881306130213080b66032326091ba60b8609890b6a183609890b681b3b130609890b69083ba7396b8a3b893b8)) = box11663_1_gram104_run0 := by decide +kernel

private def box11663_1_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram104_run0.bind (run row11663Orientation.signs 32 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163))).map Grid.toRows)
private def box11663_1_gram104_run32 : Option (Grid 12) := box11663_1_gram104_run32Rows.map Grid.ofRows
private theorem box11663_1_gram104_run32_eq : (box11663_1_gram104_run0.bind (run row11663Orientation.signs 32 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163)) = box11663_1_gram104_run32 := by decide +kernel

private def box11663_1_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram104_run32.bind (run row11663Orientation.signs 14 0x928642a5a293429321639243823193214321213032106198928642a5))).map Grid.toRows)
private def box11663_1_gram104_run64 : Option (Grid 12) := box11663_1_gram104_run64Rows.map Grid.ofRows
private theorem box11663_1_gram104_run64_eq : (box11663_1_gram104_run32.bind (run row11663Orientation.signs 14 0x928642a5a293429321639243823193214321213032106198928642a5)) = box11663_1_gram104_run64 := by decide +kernel

private theorem box11663_1_gram104_run : box11663_1_gram102_right.bind (run row11663Orientation.signs 78 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163603281302130321080b621636032326060b8619881306130213080b66032326091ba60b8609890b6a183609890b681b3b130609890b69083ba7396b8a3b893b8) = box11663_1_gram104_run64 :=
  run_from_eq row11663Orientation.signs 32 46 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163603281302130321080b621636032326060b8619881306130213080b66032326091ba60b8609890b6a183609890b681b3b130609890b69083ba7396b8a3b893b8 box11663_1_gram104_run0_eq (run_from_eq row11663Orientation.signs 32 14 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163 box11663_1_gram104_run32_eq (box11663_1_gram104_run64_eq))

private def box11663_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram104_run64 0 0 3 11 (130283595188887) false).map Grid.toRows)
private def box11663_1_gram104_left : Option (Grid 12) := box11663_1_gram104_leftRows.map Grid.ofRows
private theorem box11663_1_gram104_left_eq : splitChild? row11663Orientation.signs box11663_1_gram104_run64 0 0 3 11 (130283595188887) false = box11663_1_gram104_left := by decide +kernel

private def box11663_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram104_run64 0 0 3 11 (130283595188887) true).map Grid.toRows)
private def box11663_1_gram104_right : Option (Grid 12) := box11663_1_gram104_rightRows.map Grid.ofRows
private theorem box11663_1_gram104_right_eq : splitChild? row11663Orientation.signs box11663_1_gram104_run64 0 0 3 11 (130283595188887) true = box11663_1_gram104_right := by decide +kernel

private def box11663_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram104_left.bind (run row11663Orientation.signs 12 0xa254a493a293429392439382a45282319321432121303210))).map Grid.toRows)
private def box11663_1_gram105_run0 : Option (Grid 12) := box11663_1_gram105_run0Rows.map Grid.ofRows
private theorem box11663_1_gram105_run0_eq : (box11663_1_gram104_left.bind (run row11663Orientation.signs 12 0xa254a493a293429392439382a45282319321432121303210)) = box11663_1_gram105_run0 := by decide +kernel

private theorem box11663_1_gram105_run : box11663_1_gram104_left.bind (run row11663Orientation.signs 12 0xa254a493a293429392439382a45282319321432121303210) = box11663_1_gram105_run0 :=
  box11663_1_gram105_run0_eq

def box11663_1_gram105 : Tree 12 := .close 12 0xa254a493a293429392439382a45282319321432121303210
private theorem box11663_1_gram105_checked : box11663_1_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram104_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram105_run (by decide +kernel)

private def box11663_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram104_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram106_run0 : Option (Grid 12) := box11663_1_gram106_run0Rows.map Grid.ofRows
private theorem box11663_1_gram106_run0_eq : (box11663_1_gram104_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram106_run0 := by decide +kernel

private theorem box11663_1_gram106_run : box11663_1_gram104_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram106_run0 :=
  box11663_1_gram106_run0_eq

def box11663_1_gram106 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram106_checked : box11663_1_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram104_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram106_run (by decide +kernel)

def box11663_1_gram104 : Tree 12 := .split 78 0x928642a5a293429321639243823193214321213032106198928642a5a293429392632163439182319321813021303210619892b680b6b286216360328231813021303210619880b69163216361326032813021303210619880b62163603281302130321080b621636032326060b8619881306130213080b66032326091ba60b8609890b6a183609890b681b3b130609890b69083ba7396b8a3b893b8 3 11 (130283595188887) box11663_1_gram105 box11663_1_gram106
private theorem box11663_1_gram104_checked : box11663_1_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram104_run box11663_1_gram104_left_eq box11663_1_gram104_right_eq box11663_1_gram105_checked box11663_1_gram106_checked

def box11663_1_gram102 : Tree 12 := .split 4 0x60b770b3603232b0 8 11 (-106065310053813) box11663_1_gram103 box11663_1_gram104
private theorem box11663_1_gram102_checked : box11663_1_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram102_run box11663_1_gram102_left_eq box11663_1_gram102_right_eq box11663_1_gram103_checked box11663_1_gram104_checked

private theorem box11663_1_gram107_run : box11663_1_gram101_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram101_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram101_right

private def box11663_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram101_right 0 0 8 11 (-106065310053813) false).map Grid.toRows)
private def box11663_1_gram107_left : Option (Grid 12) := box11663_1_gram107_leftRows.map Grid.ofRows
private theorem box11663_1_gram107_left_eq : splitChild? row11663Orientation.signs box11663_1_gram101_right 0 0 8 11 (-106065310053813) false = box11663_1_gram107_left := by decide +kernel

private def box11663_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram101_right 0 0 8 11 (-106065310053813) true).map Grid.toRows)
private def box11663_1_gram107_right : Option (Grid 12) := box11663_1_gram107_rightRows.map Grid.ofRows
private theorem box11663_1_gram107_right_eq : splitChild? row11663Orientation.signs box11663_1_gram101_right 0 0 8 11 (-106065310053813) true = box11663_1_gram107_right := by decide +kernel

private def box11663_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram107_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram108_run0 : Option (Grid 12) := box11663_1_gram108_run0Rows.map Grid.ofRows
private theorem box11663_1_gram108_run0_eq : (box11663_1_gram107_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram108_run0 := by decide +kernel

private theorem box11663_1_gram108_run : box11663_1_gram107_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram108_run0 :=
  box11663_1_gram108_run0_eq

def box11663_1_gram108 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram108_checked : box11663_1_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram108_run (by decide +kernel)

private def box11663_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram107_right.bind (run row11663Orientation.signs 2 0x213032b0))).map Grid.toRows)
private def box11663_1_gram109_run0 : Option (Grid 12) := box11663_1_gram109_run0Rows.map Grid.ofRows
private theorem box11663_1_gram109_run0_eq : (box11663_1_gram107_right.bind (run row11663Orientation.signs 2 0x213032b0)) = box11663_1_gram109_run0 := by decide +kernel

private theorem box11663_1_gram109_run : box11663_1_gram107_right.bind (run row11663Orientation.signs 2 0x213032b0) = box11663_1_gram109_run0 :=
  box11663_1_gram109_run0_eq

private def box11663_1_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram109_run0 0 0 3 11 (135693484791665) false).map Grid.toRows)
private def box11663_1_gram109_left : Option (Grid 12) := box11663_1_gram109_leftRows.map Grid.ofRows
private theorem box11663_1_gram109_left_eq : splitChild? row11663Orientation.signs box11663_1_gram109_run0 0 0 3 11 (135693484791665) false = box11663_1_gram109_left := by decide +kernel

private def box11663_1_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram109_run0 0 0 3 11 (135693484791665) true).map Grid.toRows)
private def box11663_1_gram109_right : Option (Grid 12) := box11663_1_gram109_rightRows.map Grid.ofRows
private theorem box11663_1_gram109_right_eq : splitChild? row11663Orientation.signs box11663_1_gram109_run0 0 0 3 11 (135693484791665) true = box11663_1_gram109_right := by decide +kernel

private def box11663_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram109_left.bind (run row11663Orientation.signs 10 0x31202183321021b882b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_1_gram110_run0 : Option (Grid 12) := box11663_1_gram110_run0Rows.map Grid.ofRows
private theorem box11663_1_gram110_run0_eq : (box11663_1_gram109_left.bind (run row11663Orientation.signs 10 0x31202183321021b882b681b3b26332b0b230b130)) = box11663_1_gram110_run0 := by decide +kernel

private theorem box11663_1_gram110_run : box11663_1_gram109_left.bind (run row11663Orientation.signs 10 0x31202183321021b882b681b3b26332b0b230b130) = box11663_1_gram110_run0 :=
  box11663_1_gram110_run0_eq

def box11663_1_gram110 : Tree 12 := .close 10 0x31202183321021b882b681b3b26332b0b230b130
private theorem box11663_1_gram110_checked : box11663_1_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram109_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram110_run (by decide +kernel)

private def box11663_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram109_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram111_run0 : Option (Grid 12) := box11663_1_gram111_run0Rows.map Grid.ofRows
private theorem box11663_1_gram111_run0_eq : (box11663_1_gram109_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram111_run0 := by decide +kernel

private theorem box11663_1_gram111_run : box11663_1_gram109_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram111_run0 :=
  box11663_1_gram111_run0_eq

def box11663_1_gram111 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram111_checked : box11663_1_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram109_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram111_run (by decide +kernel)

def box11663_1_gram109 : Tree 12 := .split 2 0x213032b0 3 11 (135693484791665) box11663_1_gram110 box11663_1_gram111
private theorem box11663_1_gram109_checked : box11663_1_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram107_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram109_run box11663_1_gram109_left_eq box11663_1_gram109_right_eq box11663_1_gram110_checked box11663_1_gram111_checked

def box11663_1_gram107 : Tree 12 := .split 0 0x0 8 11 (-106065310053813) box11663_1_gram108 box11663_1_gram109
private theorem box11663_1_gram107_checked : box11663_1_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram107_run box11663_1_gram107_left_eq box11663_1_gram107_right_eq box11663_1_gram108_checked box11663_1_gram109_checked

def box11663_1_gram101 : Tree 12 := .split 6 0x76b3b3a7a3b882b6ba83b863 0 11 (165516784780697) box11663_1_gram102 box11663_1_gram107
private theorem box11663_1_gram101_checked : box11663_1_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram100_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram101_run box11663_1_gram101_left_eq box11663_1_gram101_right_eq box11663_1_gram102_checked box11663_1_gram107_checked

private theorem box11663_1_gram112_run : box11663_1_gram100_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram100_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram100_right

private def box11663_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram100_right 0 0 3 11 (157065249771694) false).map Grid.toRows)
private def box11663_1_gram112_left : Option (Grid 12) := box11663_1_gram112_leftRows.map Grid.ofRows
private theorem box11663_1_gram112_left_eq : splitChild? row11663Orientation.signs box11663_1_gram100_right 0 0 3 11 (157065249771694) false = box11663_1_gram112_left := by decide +kernel

private def box11663_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram100_right 0 0 3 11 (157065249771694) true).map Grid.toRows)
private def box11663_1_gram112_right : Option (Grid 12) := box11663_1_gram112_rightRows.map Grid.ofRows
private theorem box11663_1_gram112_right_eq : splitChild? row11663Orientation.signs box11663_1_gram100_right 0 0 3 11 (157065249771694) true = box11663_1_gram112_right := by decide +kernel

private def box11663_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram112_left.bind (run row11663Orientation.signs 1 0x76b3))).map Grid.toRows)
private def box11663_1_gram113_run0 : Option (Grid 12) := box11663_1_gram113_run0Rows.map Grid.ofRows
private theorem box11663_1_gram113_run0_eq : (box11663_1_gram112_left.bind (run row11663Orientation.signs 1 0x76b3)) = box11663_1_gram113_run0 := by decide +kernel

private theorem box11663_1_gram113_run : box11663_1_gram112_left.bind (run row11663Orientation.signs 1 0x76b3) = box11663_1_gram113_run0 :=
  box11663_1_gram113_run0_eq

private def box11663_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram113_run0 0 0 0 11 (165516784780697) false).map Grid.toRows)
private def box11663_1_gram113_left : Option (Grid 12) := box11663_1_gram113_leftRows.map Grid.ofRows
private theorem box11663_1_gram113_left_eq : splitChild? row11663Orientation.signs box11663_1_gram113_run0 0 0 0 11 (165516784780697) false = box11663_1_gram113_left := by decide +kernel

private def box11663_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram113_run0 0 0 0 11 (165516784780697) true).map Grid.toRows)
private def box11663_1_gram113_right : Option (Grid 12) := box11663_1_gram113_rightRows.map Grid.ofRows
private theorem box11663_1_gram113_right_eq : splitChild? row11663Orientation.signs box11663_1_gram113_run0 0 0 0 11 (165516784780697) true = box11663_1_gram113_right := by decide +kernel

private def box11663_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram113_left.bind (run row11663Orientation.signs 3 0x60b770b670b3))).map Grid.toRows)
private def box11663_1_gram114_run0 : Option (Grid 12) := box11663_1_gram114_run0Rows.map Grid.ofRows
private theorem box11663_1_gram114_run0_eq : (box11663_1_gram113_left.bind (run row11663Orientation.signs 3 0x60b770b670b3)) = box11663_1_gram114_run0 := by decide +kernel

private theorem box11663_1_gram114_run : box11663_1_gram113_left.bind (run row11663Orientation.signs 3 0x60b770b670b3) = box11663_1_gram114_run0 :=
  box11663_1_gram114_run0_eq

private def box11663_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram114_run0 0 0 8 11 (-46680068150408) false).map Grid.toRows)
private def box11663_1_gram114_left : Option (Grid 12) := box11663_1_gram114_leftRows.map Grid.ofRows
private theorem box11663_1_gram114_left_eq : splitChild? row11663Orientation.signs box11663_1_gram114_run0 0 0 8 11 (-46680068150408) false = box11663_1_gram114_left := by decide +kernel

private def box11663_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram114_run0 0 0 8 11 (-46680068150408) true).map Grid.toRows)
private def box11663_1_gram114_right : Option (Grid 12) := box11663_1_gram114_rightRows.map Grid.ofRows
private theorem box11663_1_gram114_right_eq : splitChild? row11663Orientation.signs box11663_1_gram114_run0 0 0 8 11 (-46680068150408) true = box11663_1_gram114_right := by decide +kernel

private def box11663_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram114_left.bind (run row11663Orientation.signs 9 0x609890b66032326064b996b893b890b882b6))).map Grid.toRows)
private def box11663_1_gram115_run0 : Option (Grid 12) := box11663_1_gram115_run0Rows.map Grid.ofRows
private theorem box11663_1_gram115_run0_eq : (box11663_1_gram114_left.bind (run row11663Orientation.signs 9 0x609890b66032326064b996b893b890b882b6)) = box11663_1_gram115_run0 := by decide +kernel

private theorem box11663_1_gram115_run : box11663_1_gram114_left.bind (run row11663Orientation.signs 9 0x609890b66032326064b996b893b890b882b6) = box11663_1_gram115_run0 :=
  box11663_1_gram115_run0_eq

private def box11663_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram115_run0 0 0 3 11 (133334497181351) false).map Grid.toRows)
private def box11663_1_gram115_left : Option (Grid 12) := box11663_1_gram115_leftRows.map Grid.ofRows
private theorem box11663_1_gram115_left_eq : splitChild? row11663Orientation.signs box11663_1_gram115_run0 0 0 3 11 (133334497181351) false = box11663_1_gram115_left := by decide +kernel

private def box11663_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram115_run0 0 0 3 11 (133334497181351) true).map Grid.toRows)
private def box11663_1_gram115_right : Option (Grid 12) := box11663_1_gram115_rightRows.map Grid.ofRows
private theorem box11663_1_gram115_right_eq : splitChild? row11663Orientation.signs box11663_1_gram115_run0 0 0 3 11 (133334497181351) true = box11663_1_gram115_right := by decide +kernel

private def box11663_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram115_left.bind (run row11663Orientation.signs 19 0xb26332b0213092b6b26332b0b26332b06130b26332b0b26332b0b26332b0b26332b0b26332b0))).map Grid.toRows)
private def box11663_1_gram116_run0 : Option (Grid 12) := box11663_1_gram116_run0Rows.map Grid.ofRows
private theorem box11663_1_gram116_run0_eq : (box11663_1_gram115_left.bind (run row11663Orientation.signs 19 0xb26332b0213092b6b26332b0b26332b06130b26332b0b26332b0b26332b0b26332b0b26332b0)) = box11663_1_gram116_run0 := by decide +kernel

private theorem box11663_1_gram116_run : box11663_1_gram115_left.bind (run row11663Orientation.signs 19 0xb26332b0213092b6b26332b0b26332b06130b26332b0b26332b0b26332b0b26332b0b26332b0) = box11663_1_gram116_run0 :=
  box11663_1_gram116_run0_eq

private def box11663_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram116_run0 0 0 0 11 (146011799694856) false).map Grid.toRows)
private def box11663_1_gram116_left : Option (Grid 12) := box11663_1_gram116_leftRows.map Grid.ofRows
private theorem box11663_1_gram116_left_eq : splitChild? row11663Orientation.signs box11663_1_gram116_run0 0 0 0 11 (146011799694856) false = box11663_1_gram116_left := by decide +kernel

private def box11663_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram116_run0 0 0 0 11 (146011799694856) true).map Grid.toRows)
private def box11663_1_gram116_right : Option (Grid 12) := box11663_1_gram116_rightRows.map Grid.ofRows
private theorem box11663_1_gram116_right_eq : splitChild? row11663Orientation.signs box11663_1_gram116_run0 0 0 0 11 (146011799694856) true = box11663_1_gram116_right := by decide +kernel

private def box11663_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram116_left.bind (run row11663Orientation.signs 32 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a29342939263913260324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b0213090b8609890b680b6b286928681b370b39132603282b032b0b130))).map Grid.toRows)
private def box11663_1_gram117_run0 : Option (Grid 12) := box11663_1_gram117_run0Rows.map Grid.ofRows
private theorem box11663_1_gram117_run0_eq : (box11663_1_gram116_left.bind (run row11663Orientation.signs 32 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a29342939263913260324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b0213090b8609890b680b6b286928681b370b39132603282b032b0b130)) = box11663_1_gram117_run0 := by decide +kernel

private def box11663_1_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram117_run0.bind (run row11663Orientation.signs 32 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a2934293926391326032))).map Grid.toRows)
private def box11663_1_gram117_run32 : Option (Grid 12) := box11663_1_gram117_run32Rows.map Grid.ofRows
private theorem box11663_1_gram117_run32_eq : (box11663_1_gram117_run0.bind (run row11663Orientation.signs 32 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a2934293926391326032)) = box11663_1_gram117_run32 := by decide +kernel

private def box11663_1_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram117_run32.bind (run row11663Orientation.signs 16 0x964343929342634264329321432142a56493a293429392632163a39243619321))).map Grid.toRows)
private def box11663_1_gram117_run64 : Option (Grid 12) := box11663_1_gram117_run64Rows.map Grid.ofRows
private theorem box11663_1_gram117_run64_eq : (box11663_1_gram117_run32.bind (run row11663Orientation.signs 16 0x964343929342634264329321432142a56493a293429392632163a39243619321)) = box11663_1_gram117_run64 := by decide +kernel

private theorem box11663_1_gram117_run : box11663_1_gram116_left.bind (run row11663Orientation.signs 80 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a29342939263913260324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b0213090b8609890b680b6b286928681b370b39132603282b032b0b130) = box11663_1_gram117_run64 :=
  run_from_eq row11663Orientation.signs 32 48 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a29342939263913260324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b0213090b8609890b680b6b286928681b370b39132603282b032b0b130 box11663_1_gram117_run0_eq (run_from_eq row11663Orientation.signs 32 16 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a2934293926391326032 box11663_1_gram117_run32_eq (box11663_1_gram117_run64_eq))

def box11663_1_gram117 : Tree 12 := .close 80 0x964343929342634264329321432142a56493a293429392632163a39243619321a4909380619890b66493a073926321639243a392a092a0626432913261324031932143219380213090b86198609890b680b642a5a693a29342939263913260324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b0213090b8609890b680b6b286928681b370b39132603282b032b0b130
private theorem box11663_1_gram117_checked : box11663_1_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram117_run (by decide +kernel)

private def box11663_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram116_right.bind (run row11663Orientation.signs 26 0x42a5a493a2934293a39293214321213092b642a5a29342932183b2634391932132b0213092b682b681b3b263913232b0b230b130))).map Grid.toRows)
private def box11663_1_gram118_run0 : Option (Grid 12) := box11663_1_gram118_run0Rows.map Grid.ofRows
private theorem box11663_1_gram118_run0_eq : (box11663_1_gram116_right.bind (run row11663Orientation.signs 26 0x42a5a493a2934293a39293214321213092b642a5a29342932183b2634391932132b0213092b682b681b3b263913232b0b230b130)) = box11663_1_gram118_run0 := by decide +kernel

private theorem box11663_1_gram118_run : box11663_1_gram116_right.bind (run row11663Orientation.signs 26 0x42a5a493a2934293a39293214321213092b642a5a29342932183b2634391932132b0213092b682b681b3b263913232b0b230b130) = box11663_1_gram118_run0 :=
  box11663_1_gram118_run0_eq

def box11663_1_gram118 : Tree 12 := .close 26 0x42a5a493a2934293a39293214321213092b642a5a29342932183b2634391932132b0213092b682b681b3b263913232b0b230b130
private theorem box11663_1_gram118_checked : box11663_1_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram118_run (by decide +kernel)

def box11663_1_gram116 : Tree 12 := .split 19 0xb26332b0213092b6b26332b0b26332b06130b26332b0b26332b0b26332b0b26332b0b26332b0 0 11 (146011799694856) box11663_1_gram117 box11663_1_gram118
private theorem box11663_1_gram116_checked : box11663_1_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram115_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram116_run box11663_1_gram116_left_eq box11663_1_gram116_right_eq box11663_1_gram117_checked box11663_1_gram118_checked

private def box11663_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram115_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_1_gram119_run0 : Option (Grid 12) := box11663_1_gram119_run0Rows.map Grid.ofRows
private theorem box11663_1_gram119_run0_eq : (box11663_1_gram115_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_1_gram119_run0 := by decide +kernel

private theorem box11663_1_gram119_run : box11663_1_gram115_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_1_gram119_run0 :=
  box11663_1_gram119_run0_eq

def box11663_1_gram119 : Tree 12 := .close 1 0x63b7
private theorem box11663_1_gram119_checked : box11663_1_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram119_run (by decide +kernel)

def box11663_1_gram115 : Tree 12 := .split 9 0x609890b66032326064b996b893b890b882b6 3 11 (133334497181351) box11663_1_gram116 box11663_1_gram119
private theorem box11663_1_gram115_checked : box11663_1_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram114_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram115_run box11663_1_gram115_left_eq box11663_1_gram115_right_eq box11663_1_gram116_checked box11663_1_gram119_checked

private def box11663_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram114_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_1_gram120_run0 : Option (Grid 12) := box11663_1_gram120_run0Rows.map Grid.ofRows
private theorem box11663_1_gram120_run0_eq : (box11663_1_gram114_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_1_gram120_run0 := by decide +kernel

private theorem box11663_1_gram120_run : box11663_1_gram114_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_1_gram120_run0 :=
  box11663_1_gram120_run0_eq

def box11663_1_gram120 : Tree 12 := .close 1 0xb986
private theorem box11663_1_gram120_checked : box11663_1_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram114_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram120_run (by decide +kernel)

def box11663_1_gram114 : Tree 12 := .split 3 0x60b770b670b3 8 11 (-46680068150408) box11663_1_gram115 box11663_1_gram120
private theorem box11663_1_gram114_checked : box11663_1_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram114_run box11663_1_gram114_left_eq box11663_1_gram114_right_eq box11663_1_gram115_checked box11663_1_gram120_checked

private theorem box11663_1_gram121_run : box11663_1_gram113_right.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram113_right :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram113_right

private def box11663_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram113_right 0 0 8 11 (-46680068150408) false).map Grid.toRows)
private def box11663_1_gram121_left : Option (Grid 12) := box11663_1_gram121_leftRows.map Grid.ofRows
private theorem box11663_1_gram121_left_eq : splitChild? row11663Orientation.signs box11663_1_gram113_right 0 0 8 11 (-46680068150408) false = box11663_1_gram121_left := by decide +kernel

private def box11663_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram113_right 0 0 8 11 (-46680068150408) true).map Grid.toRows)
private def box11663_1_gram121_right : Option (Grid 12) := box11663_1_gram121_rightRows.map Grid.ofRows
private theorem box11663_1_gram121_right_eq : splitChild? row11663Orientation.signs box11663_1_gram113_right 0 0 8 11 (-46680068150408) true = box11663_1_gram121_right := by decide +kernel

private def box11663_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram121_left.bind (run row11663Orientation.signs 2 0x96b893b8))).map Grid.toRows)
private def box11663_1_gram122_run0 : Option (Grid 12) := box11663_1_gram122_run0Rows.map Grid.ofRows
private theorem box11663_1_gram122_run0_eq : (box11663_1_gram121_left.bind (run row11663Orientation.signs 2 0x96b893b8)) = box11663_1_gram122_run0 := by decide +kernel

private theorem box11663_1_gram122_run : box11663_1_gram121_left.bind (run row11663Orientation.signs 2 0x96b893b8) = box11663_1_gram122_run0 :=
  box11663_1_gram122_run0_eq

private def box11663_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram122_run0 0 0 3 11 (133334497181351) false).map Grid.toRows)
private def box11663_1_gram122_left : Option (Grid 12) := box11663_1_gram122_leftRows.map Grid.ofRows
private theorem box11663_1_gram122_left_eq : splitChild? row11663Orientation.signs box11663_1_gram122_run0 0 0 3 11 (133334497181351) false = box11663_1_gram122_left := by decide +kernel

private def box11663_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram122_run0 0 0 3 11 (133334497181351) true).map Grid.toRows)
private def box11663_1_gram122_right : Option (Grid 12) := box11663_1_gram122_rightRows.map Grid.ofRows
private theorem box11663_1_gram122_right_eq : splitChild? row11663Orientation.signs box11663_1_gram122_run0 0 0 3 11 (133334497181351) true = box11663_1_gram122_right := by decide +kernel

private def box11663_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram122_left.bind (run row11663Orientation.signs 32 0x543243212130321053a742a5a4934293a2832183a39282317521932143212130321042a5519472b3a29342932183a39291328132439193212130321092b621838172913272b172b032b0b280213092b682b672b687b3b26332b0b230b130))).map Grid.toRows)
private def box11663_1_gram123_run0 : Option (Grid 12) := box11663_1_gram123_run0Rows.map Grid.ofRows
private theorem box11663_1_gram123_run0_eq : (box11663_1_gram122_left.bind (run row11663Orientation.signs 32 0x543243212130321053a742a5a4934293a2832183a39282317521932143212130321042a5519472b3a29342932183a39291328132439193212130321092b621838172913272b172b032b0b280213092b682b672b687b3b26332b0b230b130)) = box11663_1_gram123_run0 := by decide +kernel

private def box11663_1_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram123_run0.bind (run row11663Orientation.signs 15 0x543243212130321053a742a5a4934293a2832183a3928231752193214321))).map Grid.toRows)
private def box11663_1_gram123_run32 : Option (Grid 12) := box11663_1_gram123_run32Rows.map Grid.ofRows
private theorem box11663_1_gram123_run32_eq : (box11663_1_gram123_run0.bind (run row11663Orientation.signs 15 0x543243212130321053a742a5a4934293a2832183a3928231752193214321)) = box11663_1_gram123_run32 := by decide +kernel

private theorem box11663_1_gram123_run : box11663_1_gram122_left.bind (run row11663Orientation.signs 47 0x543243212130321053a742a5a4934293a2832183a39282317521932143212130321042a5519472b3a29342932183a39291328132439193212130321092b621838172913272b172b032b0b280213092b682b672b687b3b26332b0b230b130) = box11663_1_gram123_run32 :=
  run_from_eq row11663Orientation.signs 32 15 0x543243212130321053a742a5a4934293a2832183a39282317521932143212130321042a5519472b3a29342932183a39291328132439193212130321092b621838172913272b172b032b0b280213092b682b672b687b3b26332b0b230b130 box11663_1_gram123_run0_eq (box11663_1_gram123_run32_eq)

def box11663_1_gram123 : Tree 12 := .close 47 0x543243212130321053a742a5a4934293a2832183a39282317521932143212130321042a5519472b3a29342932183a39291328132439193212130321092b621838172913272b172b032b0b280213092b682b672b687b3b26332b0b230b130
private theorem box11663_1_gram123_checked : box11663_1_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram122_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram123_run (by decide +kernel)

private def box11663_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram122_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_1_gram124_run0 : Option (Grid 12) := box11663_1_gram124_run0Rows.map Grid.ofRows
private theorem box11663_1_gram124_run0_eq : (box11663_1_gram122_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_1_gram124_run0 := by decide +kernel

private theorem box11663_1_gram124_run : box11663_1_gram122_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_1_gram124_run0 :=
  box11663_1_gram124_run0_eq

def box11663_1_gram124 : Tree 12 := .close 1 0x63b7
private theorem box11663_1_gram124_checked : box11663_1_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram124_run (by decide +kernel)

def box11663_1_gram122 : Tree 12 := .split 2 0x96b893b8 3 11 (133334497181351) box11663_1_gram123 box11663_1_gram124
private theorem box11663_1_gram122_checked : box11663_1_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram121_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram122_run box11663_1_gram122_left_eq box11663_1_gram122_right_eq box11663_1_gram123_checked box11663_1_gram124_checked

private def box11663_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram121_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_1_gram125_run0 : Option (Grid 12) := box11663_1_gram125_run0Rows.map Grid.ofRows
private theorem box11663_1_gram125_run0_eq : (box11663_1_gram121_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_1_gram125_run0 := by decide +kernel

private theorem box11663_1_gram125_run : box11663_1_gram121_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_1_gram125_run0 :=
  box11663_1_gram125_run0_eq

def box11663_1_gram125 : Tree 12 := .close 1 0xb986
private theorem box11663_1_gram125_checked : box11663_1_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram121_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram125_run (by decide +kernel)

def box11663_1_gram121 : Tree 12 := .split 0 0x0 8 11 (-46680068150408) box11663_1_gram122 box11663_1_gram125
private theorem box11663_1_gram121_checked : box11663_1_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram121_run box11663_1_gram121_left_eq box11663_1_gram121_right_eq box11663_1_gram122_checked box11663_1_gram125_checked

def box11663_1_gram113 : Tree 12 := .split 1 0x76b3 0 11 (165516784780697) box11663_1_gram114 box11663_1_gram121
private theorem box11663_1_gram113_checked : box11663_1_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram113_run box11663_1_gram113_left_eq box11663_1_gram113_right_eq box11663_1_gram114_checked box11663_1_gram121_checked

private def box11663_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram112_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_1_gram126_run0 : Option (Grid 12) := box11663_1_gram126_run0Rows.map Grid.ofRows
private theorem box11663_1_gram126_run0_eq : (box11663_1_gram112_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_1_gram126_run0 := by decide +kernel

private theorem box11663_1_gram126_run : box11663_1_gram112_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_1_gram126_run0 :=
  box11663_1_gram126_run0_eq

def box11663_1_gram126 : Tree 12 := .close 1 0x63b7
private theorem box11663_1_gram126_checked : box11663_1_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram126_run (by decide +kernel)

def box11663_1_gram112 : Tree 12 := .split 0 0x0 3 11 (157065249771694) box11663_1_gram113 box11663_1_gram126
private theorem box11663_1_gram112_checked : box11663_1_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram100_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram112_run box11663_1_gram112_left_eq box11663_1_gram112_right_eq box11663_1_gram113_checked box11663_1_gram126_checked

def box11663_1_gram100 : Tree 12 := .split 0 0x0 8 11 (-77206308963760) box11663_1_gram101 box11663_1_gram112
private theorem box11663_1_gram100_checked : box11663_1_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram88_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram100_run box11663_1_gram100_left_eq box11663_1_gram100_right_eq box11663_1_gram101_checked box11663_1_gram112_checked

def box11663_1_gram88 : Tree 12 := .split 5 0x908393b6a3b763b7b263 0 11 (126506814609015) box11663_1_gram89 box11663_1_gram100
theorem box11663_1_gram88_checked : box11663_1_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram88_run box11663_1_gram88_left_eq box11663_1_gram88_right_eq box11663_1_gram89_checked box11663_1_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
