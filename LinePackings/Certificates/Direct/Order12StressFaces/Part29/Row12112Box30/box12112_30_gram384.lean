module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram383_left.bind (run row12112Orientation.signs 4 0x6130867365326032))).map Grid.toRows)
private def box12112_30_gram384_run0 : Option (Grid 12) := box12112_30_gram384_run0Rows.map Grid.ofRows
private theorem box12112_30_gram384_run0_eq : (box12112_30_gram383_left.bind (run row12112Orientation.signs 4 0x6130867365326032)) = box12112_30_gram384_run0 := by decide +kernel

private theorem box12112_30_gram384_run : box12112_30_gram383_left.bind (run row12112Orientation.signs 4 0x6130867365326032) = box12112_30_gram384_run0 :=
  box12112_30_gram384_run0_eq

private def box12112_30_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram384_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram384_left : Option (Grid 12) := box12112_30_gram384_leftRows.map Grid.ofRows
private theorem box12112_30_gram384_left_eq : splitChild? row12112Orientation.signs box12112_30_gram384_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram384_left := by decide +kernel

private def box12112_30_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram384_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram384_right : Option (Grid 12) := box12112_30_gram384_rightRows.map Grid.ofRows
private theorem box12112_30_gram384_right_eq : splitChild? row12112Orientation.signs box12112_30_gram384_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram384_right := by decide +kernel

private theorem box12112_30_gram385_run : box12112_30_gram384_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram384_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram384_left

private def box12112_30_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram384_left 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram385_left : Option (Grid 12) := box12112_30_gram385_leftRows.map Grid.ofRows
private theorem box12112_30_gram385_left_eq : splitChild? row12112Orientation.signs box12112_30_gram384_left 0 0 2 3 (45618446920480) false = box12112_30_gram385_left := by decide +kernel

private def box12112_30_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram384_left 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram385_right : Option (Grid 12) := box12112_30_gram385_rightRows.map Grid.ofRows
private theorem box12112_30_gram385_right_eq : splitChild? row12112Orientation.signs box12112_30_gram384_left 0 0 2 3 (45618446920480) true = box12112_30_gram385_right := by decide +kernel

private def box12112_30_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram385_left.bind (run row12112Orientation.signs 7 0x4381813281635162863261322130))).map Grid.toRows)
private def box12112_30_gram386_run0 : Option (Grid 12) := box12112_30_gram386_run0Rows.map Grid.ofRows
private theorem box12112_30_gram386_run0_eq : (box12112_30_gram385_left.bind (run row12112Orientation.signs 7 0x4381813281635162863261322130)) = box12112_30_gram386_run0 := by decide +kernel

private theorem box12112_30_gram386_run : box12112_30_gram385_left.bind (run row12112Orientation.signs 7 0x4381813281635162863261322130) = box12112_30_gram386_run0 :=
  box12112_30_gram386_run0_eq

private def box12112_30_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram386_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram386_left : Option (Grid 12) := box12112_30_gram386_leftRows.map Grid.ofRows
private theorem box12112_30_gram386_left_eq : splitChild? row12112Orientation.signs box12112_30_gram386_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram386_left := by decide +kernel

private def box12112_30_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram386_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram386_right : Option (Grid 12) := box12112_30_gram386_rightRows.map Grid.ofRows
private theorem box12112_30_gram386_right_eq : splitChild? row12112Orientation.signs box12112_30_gram386_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram386_right := by decide +kernel

private def box12112_30_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram386_left.bind (run row12112Orientation.signs 5 0x43106532613260324031))).map Grid.toRows)
private def box12112_30_gram387_run0 : Option (Grid 12) := box12112_30_gram387_run0Rows.map Grid.ofRows
private theorem box12112_30_gram387_run0_eq : (box12112_30_gram386_left.bind (run row12112Orientation.signs 5 0x43106532613260324031)) = box12112_30_gram387_run0 := by decide +kernel

private theorem box12112_30_gram387_run : box12112_30_gram386_left.bind (run row12112Orientation.signs 5 0x43106532613260324031) = box12112_30_gram387_run0 :=
  box12112_30_gram387_run0_eq

private def box12112_30_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram387_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram387_left : Option (Grid 12) := box12112_30_gram387_leftRows.map Grid.ofRows
private theorem box12112_30_gram387_left_eq : splitChild? row12112Orientation.signs box12112_30_gram387_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram387_left := by decide +kernel

private def box12112_30_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram387_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram387_right : Option (Grid 12) := box12112_30_gram387_rightRows.map Grid.ofRows
private theorem box12112_30_gram387_right_eq : splitChild? row12112Orientation.signs box12112_30_gram387_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram387_right := by decide +kernel

private def box12112_30_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram387_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632))).map Grid.toRows)
private def box12112_30_gram388_run0 : Option (Grid 12) := box12112_30_gram388_run0Rows.map Grid.ofRows
private theorem box12112_30_gram388_run0_eq : (box12112_30_gram387_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632)) = box12112_30_gram388_run0 := by decide +kernel

private theorem box12112_30_gram388_run : box12112_30_gram387_left.bind (run row12112Orientation.signs 9 0x829692859563938293629286658253828632) = box12112_30_gram388_run0 :=
  box12112_30_gram388_run0_eq

def box12112_30_gram388 : Tree 12 := .close 9 0x829692859563938293629286658253828632
private theorem box12112_30_gram388_checked : box12112_30_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram388_run (by decide +kernel)

private def box12112_30_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram387_right.bind (run row12112Orientation.signs 32 0x816464838463816361434382428184314321429661946481849064809052843140314310956392639582936240319283918250829362506243819286658286328132))).map Grid.toRows)
private def box12112_30_gram389_run0 : Option (Grid 12) := box12112_30_gram389_run0Rows.map Grid.ofRows
private theorem box12112_30_gram389_run0_eq : (box12112_30_gram387_right.bind (run row12112Orientation.signs 32 0x816464838463816361434382428184314321429661946481849064809052843140314310956392639582936240319283918250829362506243819286658286328132)) = box12112_30_gram389_run0 := by decide +kernel

private def box12112_30_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram389_run0.bind (run row12112Orientation.signs 1 0x8164))).map Grid.toRows)
private def box12112_30_gram389_run32 : Option (Grid 12) := box12112_30_gram389_run32Rows.map Grid.ofRows
private theorem box12112_30_gram389_run32_eq : (box12112_30_gram389_run0.bind (run row12112Orientation.signs 1 0x8164)) = box12112_30_gram389_run32 := by decide +kernel

private theorem box12112_30_gram389_run : box12112_30_gram387_right.bind (run row12112Orientation.signs 33 0x816464838463816361434382428184314321429661946481849064809052843140314310956392639582936240319283918250829362506243819286658286328132) = box12112_30_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x816464838463816361434382428184314321429661946481849064809052843140314310956392639582936240319283918250829362506243819286658286328132 box12112_30_gram389_run0_eq (box12112_30_gram389_run32_eq)

def box12112_30_gram389 : Tree 12 := .close 33 0x816464838463816361434382428184314321429661946481849064809052843140314310956392639582936240319283918250829362506243819286658286328132
private theorem box12112_30_gram389_checked : box12112_30_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram389_run (by decide +kernel)

def box12112_30_gram387 : Tree 12 := .split 5 0x43106532613260324031 2 8 (-108467895340889) box12112_30_gram388 box12112_30_gram389
private theorem box12112_30_gram387_checked : box12112_30_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram387_run box12112_30_gram387_left_eq box12112_30_gram387_right_eq box12112_30_gram388_checked box12112_30_gram389_checked

private def box12112_30_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram386_right.bind (run row12112Orientation.signs 12 0x431092839362403143109286b37676838632613260324031))).map Grid.toRows)
private def box12112_30_gram390_run0 : Option (Grid 12) := box12112_30_gram390_run0Rows.map Grid.ofRows
private theorem box12112_30_gram390_run0_eq : (box12112_30_gram386_right.bind (run row12112Orientation.signs 12 0x431092839362403143109286b37676838632613260324031)) = box12112_30_gram390_run0 := by decide +kernel

private theorem box12112_30_gram390_run : box12112_30_gram386_right.bind (run row12112Orientation.signs 12 0x431092839362403143109286b37676838632613260324031) = box12112_30_gram390_run0 :=
  box12112_30_gram390_run0_eq

private def box12112_30_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram390_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram390_left : Option (Grid 12) := box12112_30_gram390_leftRows.map Grid.ofRows
private theorem box12112_30_gram390_left_eq : splitChild? row12112Orientation.signs box12112_30_gram390_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram390_left := by decide +kernel

private def box12112_30_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram390_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram390_right : Option (Grid 12) := box12112_30_gram390_rightRows.map Grid.ofRows
private theorem box12112_30_gram390_right_eq : splitChild? row12112Orientation.signs box12112_30_gram390_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram390_right := by decide +kernel

private def box12112_30_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram390_left.bind (run row12112Orientation.signs 32 0x54964296b263b3726480b2638453b3724031431040314310b2634031431040314310403143104031431040314310b37240319563b263516393626532513243819286728351639582538286328132))).map Grid.toRows)
private def box12112_30_gram391_run0 : Option (Grid 12) := box12112_30_gram391_run0Rows.map Grid.ofRows
private theorem box12112_30_gram391_run0_eq : (box12112_30_gram390_left.bind (run row12112Orientation.signs 32 0x54964296b263b3726480b2638453b3724031431040314310b2634031431040314310403143104031431040314310b37240319563b263516393626532513243819286728351639582538286328132)) = box12112_30_gram391_run0 := by decide +kernel

private def box12112_30_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram391_run0.bind (run row12112Orientation.signs 7 0x54964296b263b3726480b2638453))).map Grid.toRows)
private def box12112_30_gram391_run32 : Option (Grid 12) := box12112_30_gram391_run32Rows.map Grid.ofRows
private theorem box12112_30_gram391_run32_eq : (box12112_30_gram391_run0.bind (run row12112Orientation.signs 7 0x54964296b263b3726480b2638453)) = box12112_30_gram391_run32 := by decide +kernel

private theorem box12112_30_gram391_run : box12112_30_gram390_left.bind (run row12112Orientation.signs 39 0x54964296b263b3726480b2638453b3724031431040314310b2634031431040314310403143104031431040314310b37240319563b263516393626532513243819286728351639582538286328132) = box12112_30_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x54964296b263b3726480b2638453b3724031431040314310b2634031431040314310403143104031431040314310b37240319563b263516393626532513243819286728351639582538286328132 box12112_30_gram391_run0_eq (box12112_30_gram391_run32_eq)

private def box12112_30_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram391_run32 0 0 2 3 (37747409437041) false).map Grid.toRows)
private def box12112_30_gram391_left : Option (Grid 12) := box12112_30_gram391_leftRows.map Grid.ofRows
private theorem box12112_30_gram391_left_eq : splitChild? row12112Orientation.signs box12112_30_gram391_run32 0 0 2 3 (37747409437041) false = box12112_30_gram391_left := by decide +kernel

private def box12112_30_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram391_run32 0 0 2 3 (37747409437041) true).map Grid.toRows)
private def box12112_30_gram391_right : Option (Grid 12) := box12112_30_gram391_rightRows.map Grid.ofRows
private theorem box12112_30_gram391_right_eq : splitChild? row12112Orientation.signs box12112_30_gram391_run32 0 0 2 3 (37747409437041) true = box12112_30_gram391_right := by decide +kernel

private def box12112_30_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram391_left.bind (run row12112Orientation.signs 12 0x864184314321429664818431648092868632813261322130))).map Grid.toRows)
private def box12112_30_gram392_run0 : Option (Grid 12) := box12112_30_gram392_run0Rows.map Grid.ofRows
private theorem box12112_30_gram392_run0_eq : (box12112_30_gram391_left.bind (run row12112Orientation.signs 12 0x864184314321429664818431648092868632813261322130)) = box12112_30_gram392_run0 := by decide +kernel

private theorem box12112_30_gram392_run : box12112_30_gram391_left.bind (run row12112Orientation.signs 12 0x864184314321429664818431648092868632813261322130) = box12112_30_gram392_run0 :=
  box12112_30_gram392_run0_eq

def box12112_30_gram392 : Tree 12 := .close 12 0x864184314321429664818431648092868632813261322130
private theorem box12112_30_gram392_checked : box12112_30_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram392_run (by decide +kernel)

private def box12112_30_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram391_right.bind (run row12112Orientation.signs 12 0x81648463864343b2b4326432613242814251843143212130))).map Grid.toRows)
private def box12112_30_gram393_run0 : Option (Grid 12) := box12112_30_gram393_run0Rows.map Grid.ofRows
private theorem box12112_30_gram393_run0_eq : (box12112_30_gram391_right.bind (run row12112Orientation.signs 12 0x81648463864343b2b4326432613242814251843143212130)) = box12112_30_gram393_run0 := by decide +kernel

private theorem box12112_30_gram393_run : box12112_30_gram391_right.bind (run row12112Orientation.signs 12 0x81648463864343b2b4326432613242814251843143212130) = box12112_30_gram393_run0 :=
  box12112_30_gram393_run0_eq

def box12112_30_gram393 : Tree 12 := .close 12 0x81648463864343b2b4326432613242814251843143212130
private theorem box12112_30_gram393_checked : box12112_30_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram391_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram393_run (by decide +kernel)

def box12112_30_gram391 : Tree 12 := .split 39 0x54964296b263b3726480b2638453b3724031431040314310b2634031431040314310403143104031431040314310b37240319563b263516393626532513243819286728351639582538286328132 2 3 (37747409437041) box12112_30_gram392 box12112_30_gram393
private theorem box12112_30_gram391_checked : box12112_30_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram390_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram391_run box12112_30_gram391_left_eq box12112_30_gram391_right_eq box12112_30_gram392_checked box12112_30_gram393_checked

private def box12112_30_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram390_right.bind (run row12112Orientation.signs 32 0x816481636143648243828432843142314321426343b2b43264814281843142314310b3874296b873b863b26364818431403164804310b387b873b8634031b387b873b8638453b3724381b27676837283538286328132))).map Grid.toRows)
private def box12112_30_gram394_run0 : Option (Grid 12) := box12112_30_gram394_run0Rows.map Grid.ofRows
private theorem box12112_30_gram394_run0_eq : (box12112_30_gram390_right.bind (run row12112Orientation.signs 32 0x816481636143648243828432843142314321426343b2b43264814281843142314310b3874296b873b863b26364818431403164804310b387b873b8634031b387b873b8638453b3724381b27676837283538286328132)) = box12112_30_gram394_run0 := by decide +kernel

private def box12112_30_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram394_run0.bind (run row12112Orientation.signs 11 0x816481636143648243828432843142314321426343b2))).map Grid.toRows)
private def box12112_30_gram394_run32 : Option (Grid 12) := box12112_30_gram394_run32Rows.map Grid.ofRows
private theorem box12112_30_gram394_run32_eq : (box12112_30_gram394_run0.bind (run row12112Orientation.signs 11 0x816481636143648243828432843142314321426343b2)) = box12112_30_gram394_run32 := by decide +kernel

private theorem box12112_30_gram394_run : box12112_30_gram390_right.bind (run row12112Orientation.signs 43 0x816481636143648243828432843142314321426343b2b43264814281843142314310b3874296b873b863b26364818431403164804310b387b873b8634031b387b873b8638453b3724381b27676837283538286328132) = box12112_30_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x816481636143648243828432843142314321426343b2b43264814281843142314310b3874296b873b863b26364818431403164804310b387b873b8634031b387b873b8638453b3724381b27676837283538286328132 box12112_30_gram394_run0_eq (box12112_30_gram394_run32_eq)

def box12112_30_gram394 : Tree 12 := .close 43 0x816481636143648243828432843142314321426343b2b43264814281843142314310b3874296b873b863b26364818431403164804310b387b873b8634031b387b873b8638453b3724381b27676837283538286328132
private theorem box12112_30_gram394_checked : box12112_30_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram394_run (by decide +kernel)

def box12112_30_gram390 : Tree 12 := .split 12 0x431092839362403143109286b37676838632613260324031 2 8 (-108467895340889) box12112_30_gram391 box12112_30_gram394
private theorem box12112_30_gram390_checked : box12112_30_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram390_run box12112_30_gram390_left_eq box12112_30_gram390_right_eq box12112_30_gram391_checked box12112_30_gram394_checked

def box12112_30_gram386 : Tree 12 := .split 7 0x4381813281635162863261322130 3 6 (-60312637288998) box12112_30_gram387 box12112_30_gram390
private theorem box12112_30_gram386_checked : box12112_30_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram386_run box12112_30_gram386_left_eq box12112_30_gram386_right_eq box12112_30_gram387_checked box12112_30_gram390_checked

private def box12112_30_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram385_right.bind (run row12112Orientation.signs 9 0x815271325132927172835382516261322130))).map Grid.toRows)
private def box12112_30_gram395_run0 : Option (Grid 12) := box12112_30_gram395_run0Rows.map Grid.ofRows
private theorem box12112_30_gram395_run0_eq : (box12112_30_gram385_right.bind (run row12112Orientation.signs 9 0x815271325132927172835382516261322130)) = box12112_30_gram395_run0 := by decide +kernel

private theorem box12112_30_gram395_run : box12112_30_gram385_right.bind (run row12112Orientation.signs 9 0x815271325132927172835382516261322130) = box12112_30_gram395_run0 :=
  box12112_30_gram395_run0_eq

private def box12112_30_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram395_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram395_left : Option (Grid 12) := box12112_30_gram395_leftRows.map Grid.ofRows
private theorem box12112_30_gram395_left_eq : splitChild? row12112Orientation.signs box12112_30_gram395_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram395_left := by decide +kernel

private def box12112_30_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram395_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram395_right : Option (Grid 12) := box12112_30_gram395_rightRows.map Grid.ofRows
private theorem box12112_30_gram395_right_eq : splitChild? row12112Orientation.signs box12112_30_gram395_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram395_right := by decide +kernel

private def box12112_30_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram395_left.bind (run row12112Orientation.signs 4 0x9362928686326532))).map Grid.toRows)
private def box12112_30_gram396_run0 : Option (Grid 12) := box12112_30_gram396_run0Rows.map Grid.ofRows
private theorem box12112_30_gram396_run0_eq : (box12112_30_gram395_left.bind (run row12112Orientation.signs 4 0x9362928686326532)) = box12112_30_gram396_run0 := by decide +kernel

private theorem box12112_30_gram396_run : box12112_30_gram395_left.bind (run row12112Orientation.signs 4 0x9362928686326532) = box12112_30_gram396_run0 :=
  box12112_30_gram396_run0_eq

private def box12112_30_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram396_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram396_left : Option (Grid 12) := box12112_30_gram396_leftRows.map Grid.ofRows
private theorem box12112_30_gram396_left_eq : splitChild? row12112Orientation.signs box12112_30_gram396_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram396_left := by decide +kernel

private def box12112_30_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram396_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram396_right : Option (Grid 12) := box12112_30_gram396_rightRows.map Grid.ofRows
private theorem box12112_30_gram396_right_eq : splitChild? row12112Orientation.signs box12112_30_gram396_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram396_right := by decide +kernel

private def box12112_30_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram396_left.bind (run row12112Orientation.signs 16 0x6593956395829562936292717296928676839283728365825382918286328132))).map Grid.toRows)
private def box12112_30_gram397_run0 : Option (Grid 12) := box12112_30_gram397_run0Rows.map Grid.ofRows
private theorem box12112_30_gram397_run0_eq : (box12112_30_gram396_left.bind (run row12112Orientation.signs 16 0x6593956395829562936292717296928676839283728365825382918286328132)) = box12112_30_gram397_run0 := by decide +kernel

private theorem box12112_30_gram397_run : box12112_30_gram396_left.bind (run row12112Orientation.signs 16 0x6593956395829562936292717296928676839283728365825382918286328132) = box12112_30_gram397_run0 :=
  box12112_30_gram397_run0_eq

def box12112_30_gram397 : Tree 12 := .close 16 0x6593956395829562936292717296928676839283728365825382918286328132
private theorem box12112_30_gram397_checked : box12112_30_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram397_run (by decide +kernel)

private def box12112_30_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram396_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632))).map Grid.toRows)
private def box12112_30_gram398_run0 : Option (Grid 12) := box12112_30_gram398_run0Rows.map Grid.ofRows
private theorem box12112_30_gram398_run0_eq : (box12112_30_gram396_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632)) = box12112_30_gram398_run0 := by decide +kernel

private theorem box12112_30_gram398_run : box12112_30_gram396_right.bind (run row12112Orientation.signs 11 0x92769285956395829382928676839283728353828632) = box12112_30_gram398_run0 :=
  box12112_30_gram398_run0_eq

def box12112_30_gram398 : Tree 12 := .close 11 0x92769285956395829382928676839283728353828632
private theorem box12112_30_gram398_checked : box12112_30_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram398_run (by decide +kernel)

def box12112_30_gram396 : Tree 12 := .split 4 0x9362928686326532 2 8 (-108467895340889) box12112_30_gram397 box12112_30_gram398
private theorem box12112_30_gram396_checked : box12112_30_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram396_run box12112_30_gram396_left_eq box12112_30_gram396_right_eq box12112_30_gram397_checked box12112_30_gram398_checked

private def box12112_30_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram395_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_30_gram399_run0 : Option (Grid 12) := box12112_30_gram399_run0Rows.map Grid.ofRows
private theorem box12112_30_gram399_run0_eq : (box12112_30_gram395_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_30_gram399_run0 := by decide +kernel

private theorem box12112_30_gram399_run : box12112_30_gram395_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_30_gram399_run0 :=
  box12112_30_gram399_run0_eq

private def box12112_30_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram399_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram399_left : Option (Grid 12) := box12112_30_gram399_leftRows.map Grid.ofRows
private theorem box12112_30_gram399_left_eq : splitChild? row12112Orientation.signs box12112_30_gram399_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram399_left := by decide +kernel

private def box12112_30_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram399_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram399_right : Option (Grid 12) := box12112_30_gram399_rightRows.map Grid.ofRows
private theorem box12112_30_gram399_right_eq : splitChild? row12112Orientation.signs box12112_30_gram399_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram399_right := by decide +kernel

private def box12112_30_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram399_left.bind (run row12112Orientation.signs 6 0x713292867283918286328132))).map Grid.toRows)
private def box12112_30_gram400_run0 : Option (Grid 12) := box12112_30_gram400_run0Rows.map Grid.ofRows
private theorem box12112_30_gram400_run0_eq : (box12112_30_gram399_left.bind (run row12112Orientation.signs 6 0x713292867283918286328132)) = box12112_30_gram400_run0 := by decide +kernel

private theorem box12112_30_gram400_run : box12112_30_gram399_left.bind (run row12112Orientation.signs 6 0x713292867283918286328132) = box12112_30_gram400_run0 :=
  box12112_30_gram400_run0_eq

private def box12112_30_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram400_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram400_left : Option (Grid 12) := box12112_30_gram400_leftRows.map Grid.ofRows
private theorem box12112_30_gram400_left_eq : splitChild? row12112Orientation.signs box12112_30_gram400_run0 0 0 2 3 (53489484403919) false = box12112_30_gram400_left := by decide +kernel

private def box12112_30_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram400_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram400_right : Option (Grid 12) := box12112_30_gram400_rightRows.map Grid.ofRows
private theorem box12112_30_gram400_right_eq : splitChild? row12112Orientation.signs box12112_30_gram400_run0 0 0 2 3 (53489484403919) true = box12112_30_gram400_right := by decide +kernel

private def box12112_30_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram400_left.bind (run row12112Orientation.signs 11 0x82969285956395826582538293628632653292712130))).map Grid.toRows)
private def box12112_30_gram401_run0 : Option (Grid 12) := box12112_30_gram401_run0Rows.map Grid.ofRows
private theorem box12112_30_gram401_run0_eq : (box12112_30_gram400_left.bind (run row12112Orientation.signs 11 0x82969285956395826582538293628632653292712130)) = box12112_30_gram401_run0 := by decide +kernel

private theorem box12112_30_gram401_run : box12112_30_gram400_left.bind (run row12112Orientation.signs 11 0x82969285956395826582538293628632653292712130) = box12112_30_gram401_run0 :=
  box12112_30_gram401_run0_eq

def box12112_30_gram401 : Tree 12 := .close 11 0x82969285956395826582538293628632653292712130
private theorem box12112_30_gram401_checked : box12112_30_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram401_run (by decide +kernel)

private def box12112_30_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram400_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130))).map Grid.toRows)
private def box12112_30_gram402_run0 : Option (Grid 12) := box12112_30_gram402_run0Rows.map Grid.ofRows
private theorem box12112_30_gram402_run0_eq : (box12112_30_gram400_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130)) = box12112_30_gram402_run0 := by decide +kernel

private theorem box12112_30_gram402_run : box12112_30_gram400_right.bind (run row12112Orientation.signs 11 0x92769285768395635382956293628632653292712130) = box12112_30_gram402_run0 :=
  box12112_30_gram402_run0_eq

def box12112_30_gram402 : Tree 12 := .close 11 0x92769285768395635382956293628632653292712130
private theorem box12112_30_gram402_checked : box12112_30_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram402_run (by decide +kernel)

def box12112_30_gram400 : Tree 12 := .split 6 0x713292867283918286328132 2 3 (53489484403919) box12112_30_gram401 box12112_30_gram402
private theorem box12112_30_gram400_checked : box12112_30_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram400_run box12112_30_gram400_left_eq box12112_30_gram400_right_eq box12112_30_gram401_checked box12112_30_gram402_checked

private def box12112_30_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram399_right.bind (run row12112Orientation.signs 7 0x9263958293829286928365828632))).map Grid.toRows)
private def box12112_30_gram403_run0 : Option (Grid 12) := box12112_30_gram403_run0Rows.map Grid.ofRows
private theorem box12112_30_gram403_run0_eq : (box12112_30_gram399_right.bind (run row12112Orientation.signs 7 0x9263958293829286928365828632)) = box12112_30_gram403_run0 := by decide +kernel

private theorem box12112_30_gram403_run : box12112_30_gram399_right.bind (run row12112Orientation.signs 7 0x9263958293829286928365828632) = box12112_30_gram403_run0 :=
  box12112_30_gram403_run0_eq

private def box12112_30_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram403_run0 0 0 2 3 (53489484403919) false).map Grid.toRows)
private def box12112_30_gram403_left : Option (Grid 12) := box12112_30_gram403_leftRows.map Grid.ofRows
private theorem box12112_30_gram403_left_eq : splitChild? row12112Orientation.signs box12112_30_gram403_run0 0 0 2 3 (53489484403919) false = box12112_30_gram403_left := by decide +kernel

private def box12112_30_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram403_run0 0 0 2 3 (53489484403919) true).map Grid.toRows)
private def box12112_30_gram403_right : Option (Grid 12) := box12112_30_gram403_rightRows.map Grid.ofRows
private theorem box12112_30_gram403_right_eq : splitChild? row12112Orientation.signs box12112_30_gram403_run0 0 0 2 3 (53489484403919) true = box12112_30_gram403_right := by decide +kernel

private def box12112_30_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram403_left.bind (run row12112Orientation.signs 11 0x91848493918293624381846192868632813261322130))).map Grid.toRows)
private def box12112_30_gram404_run0 : Option (Grid 12) := box12112_30_gram404_run0Rows.map Grid.ofRows
private theorem box12112_30_gram404_run0_eq : (box12112_30_gram403_left.bind (run row12112Orientation.signs 11 0x91848493918293624381846192868632813261322130)) = box12112_30_gram404_run0 := by decide +kernel

private theorem box12112_30_gram404_run : box12112_30_gram403_left.bind (run row12112Orientation.signs 11 0x91848493918293624381846192868632813261322130) = box12112_30_gram404_run0 :=
  box12112_30_gram404_run0_eq

def box12112_30_gram404 : Tree 12 := .close 11 0x91848493918293624381846192868632813261322130
private theorem box12112_30_gram404_checked : box12112_30_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram404_run (by decide +kernel)

private def box12112_30_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532))).map Grid.toRows)
private def box12112_30_gram405_run0 : Option (Grid 12) := box12112_30_gram405_run0Rows.map Grid.ofRows
private theorem box12112_30_gram405_run0_eq : (box12112_30_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532)) = box12112_30_gram405_run0 := by decide +kernel

private theorem box12112_30_gram405_run : box12112_30_gram403_right.bind (run row12112Orientation.signs 7 0x8296928595635382936286326532) = box12112_30_gram405_run0 :=
  box12112_30_gram405_run0_eq

def box12112_30_gram405 : Tree 12 := .close 7 0x8296928595635382936286326532
private theorem box12112_30_gram405_checked : box12112_30_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram405_run (by decide +kernel)

def box12112_30_gram403 : Tree 12 := .split 7 0x9263958293829286928365828632 2 3 (53489484403919) box12112_30_gram404 box12112_30_gram405
private theorem box12112_30_gram403_checked : box12112_30_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram399_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram403_run box12112_30_gram403_left_eq box12112_30_gram403_right_eq box12112_30_gram404_checked box12112_30_gram405_checked

def box12112_30_gram399 : Tree 12 := .split 1 0x9362 2 8 (-108467895340889) box12112_30_gram400 box12112_30_gram403
private theorem box12112_30_gram399_checked : box12112_30_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram399_run box12112_30_gram399_left_eq box12112_30_gram399_right_eq box12112_30_gram400_checked box12112_30_gram403_checked

def box12112_30_gram395 : Tree 12 := .split 9 0x815271325132927172835382516261322130 3 6 (-60312637288998) box12112_30_gram396 box12112_30_gram399
private theorem box12112_30_gram395_checked : box12112_30_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram395_run box12112_30_gram395_left_eq box12112_30_gram395_right_eq box12112_30_gram396_checked box12112_30_gram399_checked

def box12112_30_gram385 : Tree 12 := .split 0 0x0 2 3 (45618446920480) box12112_30_gram386 box12112_30_gram395
private theorem box12112_30_gram385_checked : box12112_30_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram385_run box12112_30_gram385_left_eq box12112_30_gram385_right_eq box12112_30_gram386_checked box12112_30_gram395_checked

private def box12112_30_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram384_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_30_gram406_run0 : Option (Grid 12) := box12112_30_gram406_run0Rows.map Grid.ofRows
private theorem box12112_30_gram406_run0_eq : (box12112_30_gram384_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_30_gram406_run0 := by decide +kernel

private theorem box12112_30_gram406_run : box12112_30_gram384_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_30_gram406_run0 :=
  box12112_30_gram406_run0_eq

private def box12112_30_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram406_run0 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram406_left : Option (Grid 12) := box12112_30_gram406_leftRows.map Grid.ofRows
private theorem box12112_30_gram406_left_eq : splitChild? row12112Orientation.signs box12112_30_gram406_run0 0 0 2 3 (45618446920480) false = box12112_30_gram406_left := by decide +kernel

private def box12112_30_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram406_run0 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram406_right : Option (Grid 12) := box12112_30_gram406_rightRows.map Grid.ofRows
private theorem box12112_30_gram406_right_eq : splitChild? row12112Orientation.signs box12112_30_gram406_run0 0 0 2 3 (45618446920480) true = box12112_30_gram406_right := by decide +kernel

private def box12112_30_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram406_left.bind (run row12112Orientation.signs 27 0x816464838463816386438431431043866184648343828431423140314310428664838431403143104031438181328163863261322130))).map Grid.toRows)
private def box12112_30_gram407_run0 : Option (Grid 12) := box12112_30_gram407_run0Rows.map Grid.ofRows
private theorem box12112_30_gram407_run0_eq : (box12112_30_gram406_left.bind (run row12112Orientation.signs 27 0x816464838463816386438431431043866184648343828431423140314310428664838431403143104031438181328163863261322130)) = box12112_30_gram407_run0 := by decide +kernel

private theorem box12112_30_gram407_run : box12112_30_gram406_left.bind (run row12112Orientation.signs 27 0x816464838463816386438431431043866184648343828431423140314310428664838431403143104031438181328163863261322130) = box12112_30_gram407_run0 :=
  box12112_30_gram407_run0_eq

def box12112_30_gram407 : Tree 12 := .close 27 0x816464838463816386438431431043866184648343828431423140314310428664838431403143104031438181328163863261322130
private theorem box12112_30_gram407_checked : box12112_30_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram407_run (by decide +kernel)

private def box12112_30_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram406_right.bind (run row12112Orientation.signs 13 0x4362643242818431432164804310421040314381863281322130))).map Grid.toRows)
private def box12112_30_gram408_run0 : Option (Grid 12) := box12112_30_gram408_run0Rows.map Grid.ofRows
private theorem box12112_30_gram408_run0_eq : (box12112_30_gram406_right.bind (run row12112Orientation.signs 13 0x4362643242818431432164804310421040314381863281322130)) = box12112_30_gram408_run0 := by decide +kernel

private theorem box12112_30_gram408_run : box12112_30_gram406_right.bind (run row12112Orientation.signs 13 0x4362643242818431432164804310421040314381863281322130) = box12112_30_gram408_run0 :=
  box12112_30_gram408_run0_eq

def box12112_30_gram408 : Tree 12 := .close 13 0x4362643242818431432164804310421040314381863281322130
private theorem box12112_30_gram408_checked : box12112_30_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram408_run (by decide +kernel)

def box12112_30_gram406 : Tree 12 := .split 2 0x42858652 2 3 (45618446920480) box12112_30_gram407 box12112_30_gram408
private theorem box12112_30_gram406_checked : box12112_30_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram406_run box12112_30_gram406_left_eq box12112_30_gram406_right_eq box12112_30_gram407_checked box12112_30_gram408_checked

def box12112_30_gram384 : Tree 12 := .split 4 0x6130867365326032 2 8 (-97240534856991) box12112_30_gram385 box12112_30_gram406
theorem box12112_30_gram384_checked : box12112_30_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram384_run box12112_30_gram384_left_eq box12112_30_gram384_right_eq box12112_30_gram385_checked box12112_30_gram406_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
