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
private def box12112_20_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram330_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_20_gram331_run0 : Option (Grid 12) := box12112_20_gram331_run0Rows.map Grid.ofRows
private theorem box12112_20_gram331_run0_eq : (box12112_20_gram330_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_20_gram331_run0 := by decide +kernel

private theorem box12112_20_gram331_run : box12112_20_gram330_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_20_gram331_run0 :=
  box12112_20_gram331_run0_eq

private def box12112_20_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram331_run0 0 0 3 6 (-53692747327481) false).map Grid.toRows)
private def box12112_20_gram331_left : Option (Grid 12) := box12112_20_gram331_leftRows.map Grid.ofRows
private theorem box12112_20_gram331_left_eq : splitChild? row12112Orientation.signs box12112_20_gram331_run0 0 0 3 6 (-53692747327481) false = box12112_20_gram331_left := by decide +kernel

private def box12112_20_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram331_run0 0 0 3 6 (-53692747327481) true).map Grid.toRows)
private def box12112_20_gram331_right : Option (Grid 12) := box12112_20_gram331_rightRows.map Grid.ofRows
private theorem box12112_20_gram331_right_eq : splitChild? row12112Orientation.signs box12112_20_gram331_run0 0 0 3 6 (-53692747327481) true = box12112_20_gram331_right := by decide +kernel

private def box12112_20_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram331_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_20_gram332_run0 : Option (Grid 12) := box12112_20_gram332_run0Rows.map Grid.ofRows
private theorem box12112_20_gram332_run0_eq : (box12112_20_gram331_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_20_gram332_run0 := by decide +kernel

private theorem box12112_20_gram332_run : box12112_20_gram331_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_20_gram332_run0 :=
  box12112_20_gram332_run0_eq

private def box12112_20_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram332_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram332_left : Option (Grid 12) := box12112_20_gram332_leftRows.map Grid.ofRows
private theorem box12112_20_gram332_left_eq : splitChild? row12112Orientation.signs box12112_20_gram332_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram332_left := by decide +kernel

private def box12112_20_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram332_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram332_right : Option (Grid 12) := box12112_20_gram332_rightRows.map Grid.ofRows
private theorem box12112_20_gram332_right_eq : splitChild? row12112Orientation.signs box12112_20_gram332_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram332_right := by decide +kernel

private def box12112_20_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram332_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram333_run0 : Option (Grid 12) := box12112_20_gram333_run0Rows.map Grid.ofRows
private theorem box12112_20_gram333_run0_eq : (box12112_20_gram332_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram333_run0 := by decide +kernel

private theorem box12112_20_gram333_run : box12112_20_gram332_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram333_run0 :=
  box12112_20_gram333_run0_eq

private def box12112_20_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram333_run0 0 0 2 3 (40489558483667) false).map Grid.toRows)
private def box12112_20_gram333_left : Option (Grid 12) := box12112_20_gram333_leftRows.map Grid.ofRows
private theorem box12112_20_gram333_left_eq : splitChild? row12112Orientation.signs box12112_20_gram333_run0 0 0 2 3 (40489558483667) false = box12112_20_gram333_left := by decide +kernel

private def box12112_20_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram333_run0 0 0 2 3 (40489558483667) true).map Grid.toRows)
private def box12112_20_gram333_right : Option (Grid 12) := box12112_20_gram333_rightRows.map Grid.ofRows
private theorem box12112_20_gram333_right_eq : splitChild? row12112Orientation.signs box12112_20_gram333_run0 0 0 2 3 (40489558483667) true = box12112_20_gram333_right := by decide +kernel

private def box12112_20_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram333_left.bind (run row12112Orientation.signs 32 0x42634321648042638431403143216480426384314321426364804310843140314310429642314031648043104296843140316480431084314031431040314381928393628132928681638632613260322130))).map Grid.toRows)
private def box12112_20_gram334_run0 : Option (Grid 12) := box12112_20_gram334_run0Rows.map Grid.ofRows
private theorem box12112_20_gram334_run0_eq : (box12112_20_gram333_left.bind (run row12112Orientation.signs 32 0x42634321648042638431403143216480426384314321426364804310843140314310429642314031648043104296843140316480431084314031431040314381928393628132928681638632613260322130)) = box12112_20_gram334_run0 := by decide +kernel

private def box12112_20_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram334_run0.bind (run row12112Orientation.signs 9 0x426343216480426384314031432164804263))).map Grid.toRows)
private def box12112_20_gram334_run32 : Option (Grid 12) := box12112_20_gram334_run32Rows.map Grid.ofRows
private theorem box12112_20_gram334_run32_eq : (box12112_20_gram334_run0.bind (run row12112Orientation.signs 9 0x426343216480426384314031432164804263)) = box12112_20_gram334_run32 := by decide +kernel

private theorem box12112_20_gram334_run : box12112_20_gram333_left.bind (run row12112Orientation.signs 41 0x42634321648042638431403143216480426384314321426364804310843140314310429642314031648043104296843140316480431084314031431040314381928393628132928681638632613260322130) = box12112_20_gram334_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x42634321648042638431403143216480426384314321426364804310843140314310429642314031648043104296843140316480431084314031431040314381928393628132928681638632613260322130 box12112_20_gram334_run0_eq (box12112_20_gram334_run32_eq)

private def box12112_20_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram334_run32 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram334_left : Option (Grid 12) := box12112_20_gram334_leftRows.map Grid.ofRows
private theorem box12112_20_gram334_left_eq : splitChild? row12112Orientation.signs box12112_20_gram334_run32 0 0 3 6 (-65572734031517) false = box12112_20_gram334_left := by decide +kernel

private def box12112_20_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram334_run32 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram334_right : Option (Grid 12) := box12112_20_gram334_rightRows.map Grid.ofRows
private theorem box12112_20_gram334_right_eq : splitChild? row12112Orientation.signs box12112_20_gram334_run32 0 0 3 6 (-65572734031517) true = box12112_20_gram334_right := by decide +kernel

private def box12112_20_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram334_left.bind (run row12112Orientation.signs 11 0x86434382843242818431439693626432428184314321))).map Grid.toRows)
private def box12112_20_gram335_run0 : Option (Grid 12) := box12112_20_gram335_run0Rows.map Grid.ofRows
private theorem box12112_20_gram335_run0_eq : (box12112_20_gram334_left.bind (run row12112Orientation.signs 11 0x86434382843242818431439693626432428184314321)) = box12112_20_gram335_run0 := by decide +kernel

private theorem box12112_20_gram335_run : box12112_20_gram334_left.bind (run row12112Orientation.signs 11 0x86434382843242818431439693626432428184314321) = box12112_20_gram335_run0 :=
  box12112_20_gram335_run0_eq

def box12112_20_gram335 : Tree 12 := .close 11 0x86434382843242818431439693626432428184314321
private theorem box12112_20_gram335_checked : box12112_20_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram334_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram335_run (by decide +kernel)

private def box12112_20_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram334_right.bind (run row12112Orientation.signs 11 0x81646483846386434382428184314321426386326132))).map Grid.toRows)
private def box12112_20_gram336_run0 : Option (Grid 12) := box12112_20_gram336_run0Rows.map Grid.ofRows
private theorem box12112_20_gram336_run0_eq : (box12112_20_gram334_right.bind (run row12112Orientation.signs 11 0x81646483846386434382428184314321426386326132)) = box12112_20_gram336_run0 := by decide +kernel

private theorem box12112_20_gram336_run : box12112_20_gram334_right.bind (run row12112Orientation.signs 11 0x81646483846386434382428184314321426386326132) = box12112_20_gram336_run0 :=
  box12112_20_gram336_run0_eq

def box12112_20_gram336 : Tree 12 := .close 11 0x81646483846386434382428184314321426386326132
private theorem box12112_20_gram336_checked : box12112_20_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram336_run (by decide +kernel)

def box12112_20_gram334 : Tree 12 := .split 41 0x42634321648042638431403143216480426384314321426364804310843140314310429642314031648043104296843140316480431084314031431040314381928393628132928681638632613260322130 3 6 (-65572734031517) box12112_20_gram335 box12112_20_gram336
private theorem box12112_20_gram334_checked : box12112_20_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram334_run box12112_20_gram334_left_eq box12112_20_gram334_right_eq box12112_20_gram335_checked box12112_20_gram336_checked

private def box12112_20_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram333_right.bind (run row12112Orientation.signs 8 0x92835163936251626132513292712130))).map Grid.toRows)
private def box12112_20_gram337_run0 : Option (Grid 12) := box12112_20_gram337_run0Rows.map Grid.ofRows
private theorem box12112_20_gram337_run0_eq : (box12112_20_gram333_right.bind (run row12112Orientation.signs 8 0x92835163936251626132513292712130)) = box12112_20_gram337_run0 := by decide +kernel

private theorem box12112_20_gram337_run : box12112_20_gram333_right.bind (run row12112Orientation.signs 8 0x92835163936251626132513292712130) = box12112_20_gram337_run0 :=
  box12112_20_gram337_run0_eq

private def box12112_20_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram337_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram337_left : Option (Grid 12) := box12112_20_gram337_leftRows.map Grid.ofRows
private theorem box12112_20_gram337_left_eq : splitChild? row12112Orientation.signs box12112_20_gram337_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram337_left := by decide +kernel

private def box12112_20_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram337_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram337_right : Option (Grid 12) := box12112_20_gram337_rightRows.map Grid.ofRows
private theorem box12112_20_gram337_right_eq : splitChild? row12112Orientation.signs box12112_20_gram337_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram337_right := by decide +kernel

private def box12112_20_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram337_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532))).map Grid.toRows)
private def box12112_20_gram338_run0 : Option (Grid 12) := box12112_20_gram338_run0Rows.map Grid.ofRows
private theorem box12112_20_gram338_run0_eq : (box12112_20_gram337_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532)) = box12112_20_gram338_run0 := by decide +kernel

private theorem box12112_20_gram338_run : box12112_20_gram337_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532) = box12112_20_gram338_run0 :=
  box12112_20_gram338_run0_eq

def box12112_20_gram338 : Tree 12 := .close 11 0x98628652659882969286928595639562936286326532
private theorem box12112_20_gram338_checked : box12112_20_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram338_run (by decide +kernel)

private def box12112_20_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram337_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_20_gram339_run0 : Option (Grid 12) := box12112_20_gram339_run0Rows.map Grid.ofRows
private theorem box12112_20_gram339_run0_eq : (box12112_20_gram337_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_20_gram339_run0 := by decide +kernel

private theorem box12112_20_gram339_run : box12112_20_gram337_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_20_gram339_run0 :=
  box12112_20_gram339_run0_eq

private def box12112_20_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram339_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram339_left : Option (Grid 12) := box12112_20_gram339_leftRows.map Grid.ofRows
private theorem box12112_20_gram339_left_eq : splitChild? row12112Orientation.signs box12112_20_gram339_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram339_left := by decide +kernel

private def box12112_20_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram339_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram339_right : Option (Grid 12) := box12112_20_gram339_rightRows.map Grid.ofRows
private theorem box12112_20_gram339_right_eq : splitChild? row12112Orientation.signs box12112_20_gram339_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram339_right := by decide +kernel

private def box12112_20_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram339_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632))).map Grid.toRows)
private def box12112_20_gram340_run0 : Option (Grid 12) := box12112_20_gram340_run0Rows.map Grid.ofRows
private theorem box12112_20_gram340_run0_eq : (box12112_20_gram339_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632)) = box12112_20_gram340_run0 := by decide +kernel

private theorem box12112_20_gram340_run : box12112_20_gram339_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632) = box12112_20_gram340_run0 :=
  box12112_20_gram340_run0_eq

def box12112_20_gram340 : Tree 12 := .close 8 0x82969286928595639582658253828632
private theorem box12112_20_gram340_checked : box12112_20_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram340_run (by decide +kernel)

private def box12112_20_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram339_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132))).map Grid.toRows)
private def box12112_20_gram341_run0 : Option (Grid 12) := box12112_20_gram341_run0Rows.map Grid.ofRows
private theorem box12112_20_gram341_run0_eq : (box12112_20_gram339_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132)) = box12112_20_gram341_run0 := by decide +kernel

private theorem box12112_20_gram341_run : box12112_20_gram339_right.bind (run row12112Orientation.signs 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132) = box12112_20_gram341_run0 :=
  box12112_20_gram341_run0_eq

def box12112_20_gram341 : Tree 12 := .close 19 0x6194648284524231431043814251405154964285956395826582538291825182508286328132
private theorem box12112_20_gram341_checked : box12112_20_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram341_run (by decide +kernel)

def box12112_20_gram339 : Tree 12 := .split 1 0x6532 2 8 (-104582511931713) box12112_20_gram340 box12112_20_gram341
private theorem box12112_20_gram339_checked : box12112_20_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram339_run box12112_20_gram339_left_eq box12112_20_gram339_right_eq box12112_20_gram340_checked box12112_20_gram341_checked

def box12112_20_gram337 : Tree 12 := .split 8 0x92835163936251626132513292712130 3 6 (-65572734031517) box12112_20_gram338 box12112_20_gram339
private theorem box12112_20_gram337_checked : box12112_20_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram337_run box12112_20_gram337_left_eq box12112_20_gram337_right_eq box12112_20_gram338_checked box12112_20_gram339_checked

def box12112_20_gram333 : Tree 12 := .split 1 0x7283 2 3 (40489558483667) box12112_20_gram334 box12112_20_gram337
private theorem box12112_20_gram333_checked : box12112_20_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram333_run box12112_20_gram333_left_eq box12112_20_gram333_right_eq box12112_20_gram334_checked box12112_20_gram337_checked

private def box12112_20_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram332_right.bind (run row12112Orientation.signs 4 0x9286863242858652))).map Grid.toRows)
private def box12112_20_gram342_run0 : Option (Grid 12) := box12112_20_gram342_run0Rows.map Grid.ofRows
private theorem box12112_20_gram342_run0_eq : (box12112_20_gram332_right.bind (run row12112Orientation.signs 4 0x9286863242858652)) = box12112_20_gram342_run0 := by decide +kernel

private theorem box12112_20_gram342_run : box12112_20_gram332_right.bind (run row12112Orientation.signs 4 0x9286863242858652) = box12112_20_gram342_run0 :=
  box12112_20_gram342_run0_eq

private def box12112_20_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram342_run0 0 0 2 3 (40489558483667) false).map Grid.toRows)
private def box12112_20_gram342_left : Option (Grid 12) := box12112_20_gram342_leftRows.map Grid.ofRows
private theorem box12112_20_gram342_left_eq : splitChild? row12112Orientation.signs box12112_20_gram342_run0 0 0 2 3 (40489558483667) false = box12112_20_gram342_left := by decide +kernel

private def box12112_20_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram342_run0 0 0 2 3 (40489558483667) true).map Grid.toRows)
private def box12112_20_gram342_right : Option (Grid 12) := box12112_20_gram342_rightRows.map Grid.ofRows
private theorem box12112_20_gram342_right_eq : splitChild? row12112Orientation.signs box12112_20_gram342_run0 0 0 2 3 (40489558483667) true = box12112_20_gram342_right := by decide +kernel

private def box12112_20_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram342_left.bind (run row12112Orientation.signs 29 0x32b77296928686b376b3b873b263863263b7b3877683b873b863863263b7b38776839283b873b3729362b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_20_gram343_run0 : Option (Grid 12) := box12112_20_gram343_run0Rows.map Grid.ofRows
private theorem box12112_20_gram343_run0_eq : (box12112_20_gram342_left.bind (run row12112Orientation.signs 29 0x32b77296928686b376b3b873b263863263b7b3877683b873b863863263b7b38776839283b873b3729362b832863263b7b376b276768372838632)) = box12112_20_gram343_run0 := by decide +kernel

private theorem box12112_20_gram343_run : box12112_20_gram342_left.bind (run row12112Orientation.signs 29 0x32b77296928686b376b3b873b263863263b7b3877683b873b863863263b7b38776839283b873b3729362b832863263b7b376b276768372838632) = box12112_20_gram343_run0 :=
  box12112_20_gram343_run0_eq

def box12112_20_gram343 : Tree 12 := .close 29 0x32b77296928686b376b3b873b263863263b7b3877683b873b863863263b7b38776839283b873b3729362b832863263b7b376b276768372838632
private theorem box12112_20_gram343_checked : box12112_20_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram343_run (by decide +kernel)

private def box12112_20_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram342_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_20_gram344_run0 : Option (Grid 12) := box12112_20_gram344_run0Rows.map Grid.ofRows
private theorem box12112_20_gram344_run0_eq : (box12112_20_gram342_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_20_gram344_run0 := by decide +kernel

private theorem box12112_20_gram344_run : box12112_20_gram342_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_20_gram344_run0 :=
  box12112_20_gram344_run0_eq

def box12112_20_gram344 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_20_gram344_checked : box12112_20_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram344_run (by decide +kernel)

def box12112_20_gram342 : Tree 12 := .split 4 0x9286863242858652 2 3 (40489558483667) box12112_20_gram343 box12112_20_gram344
private theorem box12112_20_gram342_checked : box12112_20_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram342_run box12112_20_gram342_left_eq box12112_20_gram342_right_eq box12112_20_gram343_checked box12112_20_gram344_checked

def box12112_20_gram332 : Tree 12 := .split 3 0x6130b2636032 2 8 (-93128684350647) box12112_20_gram333 box12112_20_gram342
private theorem box12112_20_gram332_checked : box12112_20_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram332_run box12112_20_gram332_left_eq box12112_20_gram332_right_eq box12112_20_gram333_checked box12112_20_gram342_checked

private def box12112_20_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram331_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_20_gram345_run0 : Option (Grid 12) := box12112_20_gram345_run0Rows.map Grid.ofRows
private theorem box12112_20_gram345_run0_eq : (box12112_20_gram331_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_20_gram345_run0 := by decide +kernel

private theorem box12112_20_gram345_run : box12112_20_gram331_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_20_gram345_run0 :=
  box12112_20_gram345_run0_eq

private def box12112_20_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram345_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram345_left : Option (Grid 12) := box12112_20_gram345_leftRows.map Grid.ofRows
private theorem box12112_20_gram345_left_eq : splitChild? row12112Orientation.signs box12112_20_gram345_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram345_left := by decide +kernel

private def box12112_20_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram345_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram345_right : Option (Grid 12) := box12112_20_gram345_rightRows.map Grid.ofRows
private theorem box12112_20_gram345_right_eq : splitChild? row12112Orientation.signs box12112_20_gram345_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram345_right := by decide +kernel

private def box12112_20_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram345_left.bind (run row12112Orientation.signs 3 0x768372838632))).map Grid.toRows)
private def box12112_20_gram346_run0 : Option (Grid 12) := box12112_20_gram346_run0Rows.map Grid.ofRows
private theorem box12112_20_gram346_run0_eq : (box12112_20_gram345_left.bind (run row12112Orientation.signs 3 0x768372838632)) = box12112_20_gram346_run0 := by decide +kernel

private theorem box12112_20_gram346_run : box12112_20_gram345_left.bind (run row12112Orientation.signs 3 0x768372838632) = box12112_20_gram346_run0 :=
  box12112_20_gram346_run0_eq

private def box12112_20_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram346_run0 0 0 2 3 (40489558483667) false).map Grid.toRows)
private def box12112_20_gram346_left : Option (Grid 12) := box12112_20_gram346_leftRows.map Grid.ofRows
private theorem box12112_20_gram346_left_eq : splitChild? row12112Orientation.signs box12112_20_gram346_run0 0 0 2 3 (40489558483667) false = box12112_20_gram346_left := by decide +kernel

private def box12112_20_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram346_run0 0 0 2 3 (40489558483667) true).map Grid.toRows)
private def box12112_20_gram346_right : Option (Grid 12) := box12112_20_gram346_rightRows.map Grid.ofRows
private theorem box12112_20_gram346_right_eq : splitChild? row12112Orientation.signs box12112_20_gram346_run0 0 0 2 3 (40489558483667) true = box12112_20_gram346_right := by decide +kernel

private def box12112_20_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram346_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263b83265324031b3875386b873b263b832653243814298b38753869283b873b173b863b263b3729362653281329286b27676837283816353825162863261322130))).map Grid.toRows)
private def box12112_20_gram347_run0 : Option (Grid 12) := box12112_20_gram347_run0Rows.map Grid.ofRows
private theorem box12112_20_gram347_run0_eq : (box12112_20_gram346_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263b83265324031b3875386b873b263b832653243814298b38753869283b873b173b863b263b3729362653281329286b27676837283816353825162863261322130)) = box12112_20_gram347_run0 := by decide +kernel

private def box12112_20_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram347_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263))).map Grid.toRows)
private def box12112_20_gram347_run32 : Option (Grid 12) := box12112_20_gram347_run32Rows.map Grid.ofRows
private theorem box12112_20_gram347_run32_eq : (box12112_20_gram347_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263)) = box12112_20_gram347_run32 := by decide +kernel

private def box12112_20_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram347_run32.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5b1a4))).map Grid.toRows)
private def box12112_20_gram347_run64 : Option (Grid 12) := box12112_20_gram347_run64Rows.map Grid.ofRows
private theorem box12112_20_gram347_run64_eq : (box12112_20_gram347_run32.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5b1a4)) = box12112_20_gram347_run64 := by decide +kernel

private theorem box12112_20_gram347_run : box12112_20_gram346_left.bind (run row12112Orientation.signs 69 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263b83265324031b3875386b873b263b832653243814298b38753869283b873b173b863b263b3729362653281329286b27676837283816353825162863261322130) = box12112_20_gram347_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263b83265324031b3875386b873b263b832653243814298b38753869283b873b173b863b263b3729362653281329286b27676837283816353825162863261322130 box12112_20_gram347_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263 box12112_20_gram347_run32_eq (box12112_20_gram347_run64_eq))

def box12112_20_gram347 : Tree 12 := .close 69 0x51baa1b8a187a8b5b1a4b873b453a182b832b532b1325132431054baa7b8b3875386a8b586b3a2b3b873b273b563b2635163b832b532b432a34140314310a3b7b3875386b873b273b263b83265324031b3875386b873b263b832653243814298b38753869283b873b173b863b263b3729362653281329286b27676837283816353825162863261322130
private theorem box12112_20_gram347_checked : box12112_20_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram347_run (by decide +kernel)

private def box12112_20_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram346_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2635082b37281525132b276b16592837283506353829362516261326032503292712130))).map Grid.toRows)
private def box12112_20_gram348_run0 : Option (Grid 12) := box12112_20_gram348_run0Rows.map Grid.ofRows
private theorem box12112_20_gram348_run0_eq : (box12112_20_gram346_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2635082b37281525132b276b16592837283506353829362516261326032503292712130)) = box12112_20_gram348_run0 := by decide +kernel

private def box12112_20_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram348_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372))).map Grid.toRows)
private def box12112_20_gram348_run32 : Option (Grid 12) := box12112_20_gram348_run32Rows.map Grid.ofRows
private theorem box12112_20_gram348_run32_eq : (box12112_20_gram348_run0.bind (run row12112Orientation.signs 6 0xb263b372b263b372b263b372)) = box12112_20_gram348_run32 := by decide +kernel

private theorem box12112_20_gram348_run : box12112_20_gram346_right.bind (run row12112Orientation.signs 38 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2635082b37281525132b276b16592837283506353829362516261326032503292712130) = box12112_20_gram348_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2635082b37281525132b276b16592837283506353829362516261326032503292712130 box12112_20_gram348_run0_eq (box12112_20_gram348_run32_eq)

private def box12112_20_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram348_run32 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram348_left : Option (Grid 12) := box12112_20_gram348_leftRows.map Grid.ofRows
private theorem box12112_20_gram348_left_eq : splitChild? row12112Orientation.signs box12112_20_gram348_run32 0 0 3 6 (-41812760623445) false = box12112_20_gram348_left := by decide +kernel

private def box12112_20_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram348_run32 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram348_right : Option (Grid 12) := box12112_20_gram348_rightRows.map Grid.ofRows
private theorem box12112_20_gram348_right_eq : splitChild? row12112Orientation.signs box12112_20_gram348_run32 0 0 3 6 (-41812760623445) true = box12112_20_gram348_right := by decide +kernel

private def box12112_20_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram348_left.bind (run row12112Orientation.signs 4 0x9362653261326032))).map Grid.toRows)
private def box12112_20_gram349_run0 : Option (Grid 12) := box12112_20_gram349_run0Rows.map Grid.ofRows
private theorem box12112_20_gram349_run0_eq : (box12112_20_gram348_left.bind (run row12112Orientation.signs 4 0x9362653261326032)) = box12112_20_gram349_run0 := by decide +kernel

private theorem box12112_20_gram349_run : box12112_20_gram348_left.bind (run row12112Orientation.signs 4 0x9362653261326032) = box12112_20_gram349_run0 :=
  box12112_20_gram349_run0_eq

private def box12112_20_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram349_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram349_left : Option (Grid 12) := box12112_20_gram349_leftRows.map Grid.ofRows
private theorem box12112_20_gram349_left_eq : splitChild? row12112Orientation.signs box12112_20_gram349_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram349_left := by decide +kernel

private def box12112_20_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram349_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram349_right : Option (Grid 12) := box12112_20_gram349_rightRows.map Grid.ofRows
private theorem box12112_20_gram349_right_eq : splitChild? row12112Orientation.signs box12112_20_gram349_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram349_right := by decide +kernel

private def box12112_20_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram349_left.bind (run row12112Orientation.signs 32 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821a8b5a285b873b563b263a182b372b832a821a8b5a285b873b563b263b372a821a285b263b372a821a251a194b2639182b3725132928672836582538286328132))).map Grid.toRows)
private def box12112_20_gram350_run0 : Option (Grid 12) := box12112_20_gram350_run0Rows.map Grid.ofRows
private theorem box12112_20_gram350_run0_eq : (box12112_20_gram349_left.bind (run row12112Orientation.signs 32 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821a8b5a285b873b563b263a182b372b832a821a8b5a285b873b563b263b372a821a285b263b372a821a251a194b2639182b3725132928672836582538286328132)) = box12112_20_gram350_run0 := by decide +kernel

private def box12112_20_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram350_run0.bind (run row12112Orientation.signs 12 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821))).map Grid.toRows)
private def box12112_20_gram350_run32 : Option (Grid 12) := box12112_20_gram350_run32Rows.map Grid.ofRows
private theorem box12112_20_gram350_run32_eq : (box12112_20_gram350_run0.bind (run row12112Orientation.signs 12 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821)) = box12112_20_gram350_run32 := by decide +kernel

private theorem box12112_20_gram350_run : box12112_20_gram349_left.bind (run row12112Orientation.signs 44 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821a8b5a285b873b563b263a182b372b832a821a8b5a285b873b563b263b372a821a285b263b372a821a251a194b2639182b3725132928672836582538286328132) = box12112_20_gram350_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821a8b5a285b873b563b263a182b372b832a821a8b5a285b873b563b263b372a821a285b263b372a821a251a194b2639182b3725132928672836582538286328132 box12112_20_gram350_run0_eq (box12112_20_gram350_run32_eq)

def box12112_20_gram350 : Tree 12 := .close 44 0x32a5a365a6b3a2b3a321a3b6a685a285a182b372a352a821a8b5a285b873b563b263a182b372b832a821a8b5a285b873b563b263b372a821a285b263b372a821a251a194b2639182b3725132928672836582538286328132
private theorem box12112_20_gram350_checked : box12112_20_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram349_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram350_run (by decide +kernel)

private def box12112_20_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram349_right.bind (run row12112Orientation.signs 19 0x3160619464828452423143104381425140515496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_20_gram351_run0 : Option (Grid 12) := box12112_20_gram351_run0Rows.map Grid.ofRows
private theorem box12112_20_gram351_run0_eq : (box12112_20_gram349_right.bind (run row12112Orientation.signs 19 0x3160619464828452423143104381425140515496428595639582658253829182518286328132)) = box12112_20_gram351_run0 := by decide +kernel

private theorem box12112_20_gram351_run : box12112_20_gram349_right.bind (run row12112Orientation.signs 19 0x3160619464828452423143104381425140515496428595639582658253829182518286328132) = box12112_20_gram351_run0 :=
  box12112_20_gram351_run0_eq

def box12112_20_gram351 : Tree 12 := .close 19 0x3160619464828452423143104381425140515496428595639582658253829182518286328132
private theorem box12112_20_gram351_checked : box12112_20_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram349_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram351_run (by decide +kernel)

def box12112_20_gram349 : Tree 12 := .split 4 0x9362653261326032 2 8 (-104582511931713) box12112_20_gram350 box12112_20_gram351
private theorem box12112_20_gram349_checked : box12112_20_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram349_run box12112_20_gram349_left_eq box12112_20_gram349_right_eq box12112_20_gram350_checked box12112_20_gram351_checked

private def box12112_20_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram348_right.bind (run row12112Orientation.signs 32 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b0638063b37286326132))).map Grid.toRows)
private def box12112_20_gram352_run0 : Option (Grid 12) := box12112_20_gram352_run0Rows.map Grid.ofRows
private theorem box12112_20_gram352_run0_eq : (box12112_20_gram348_right.bind (run row12112Orientation.signs 32 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b0638063b37286326132)) = box12112_20_gram352_run0 := by decide +kernel

private def box12112_20_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram352_run0.bind (run row12112Orientation.signs 28 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_20_gram352_run32 : Option (Grid 12) := box12112_20_gram352_run32Rows.map Grid.ofRows
private theorem box12112_20_gram352_run32_eq : (box12112_20_gram352_run0.bind (run row12112Orientation.signs 28 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387)) = box12112_20_gram352_run32 := by decide +kernel

private theorem box12112_20_gram352_run : box12112_20_gram348_right.bind (run row12112Orientation.signs 60 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b0638063b37286326132) = box12112_20_gram352_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b0638063b37286326132 box12112_20_gram352_run0_eq (box12112_20_gram352_run32_eq)

private def box12112_20_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram352_run32 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram352_left : Option (Grid 12) := box12112_20_gram352_leftRows.map Grid.ofRows
private theorem box12112_20_gram352_left_eq : splitChild? row12112Orientation.signs box12112_20_gram352_run32 0 0 2 8 (-104582511931713) false = box12112_20_gram352_left := by decide +kernel

private def box12112_20_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram352_run32 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram352_right : Option (Grid 12) := box12112_20_gram352_rightRows.map Grid.ofRows
private theorem box12112_20_gram352_right_eq : splitChild? row12112Orientation.signs box12112_20_gram352_run32 0 0 2 8 (-104582511931713) true = box12112_20_gram352_right := by decide +kernel

private def box12112_20_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram352_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285a194b8738673b563b263a1829182b83265325132a251a150a0b8b3879286a8b5a285a19476b3b8738673b563b26365825382918251825082b8328132b0328032))).map Grid.toRows)
private def box12112_20_gram353_run0 : Option (Grid 12) := box12112_20_gram353_run0Rows.map Grid.ofRows
private theorem box12112_20_gram353_run0_eq : (box12112_20_gram352_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285a194b8738673b563b263a1829182b83265325132a251a150a0b8b3879286a8b5a285a19476b3b8738673b563b26365825382918251825082b8328132b0328032)) = box12112_20_gram353_run0 := by decide +kernel

private def box12112_20_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram353_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285))).map Grid.toRows)
private def box12112_20_gram353_run32 : Option (Grid 12) := box12112_20_gram353_run32Rows.map Grid.ofRows
private theorem box12112_20_gram353_run32_eq : (box12112_20_gram353_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285)) = box12112_20_gram353_run32 := by decide +kernel

private theorem box12112_20_gram353_run : box12112_20_gram352_left.bind (run row12112Orientation.signs 48 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285a194b8738673b563b263a1829182b83265325132a251a150a0b8b3879286a8b5a285a19476b3b8738673b563b26365825382918251825082b8328132b0328032) = box12112_20_gram353_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285a194b8738673b563b263a1829182b83265325132a251a150a0b8b3879286a8b5a285a19476b3b8738673b563b26365825382918251825082b8328132b0328032 box12112_20_gram353_run0_eq (box12112_20_gram353_run32_eq)

def box12112_20_gram353 : Tree 12 := .close 48 0x51baa1b8a8b5b1a5a194b873b563a1829182b832b132a251b3879286a8b5a285a194b8738673b563b263a1829182b83265325132a251a150a0b8b3879286a8b5a285a19476b3b8738673b563b26365825382918251825082b8328132b0328032
private theorem box12112_20_gram353_checked : box12112_20_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram353_run (by decide +kernel)

private def box12112_20_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram352_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_20_gram354_run0 : Option (Grid 12) := box12112_20_gram354_run0Rows.map Grid.ofRows
private theorem box12112_20_gram354_run0_eq : (box12112_20_gram352_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_20_gram354_run0 := by decide +kernel

private theorem box12112_20_gram354_run : box12112_20_gram352_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_20_gram354_run0 :=
  box12112_20_gram354_run0_eq

def box12112_20_gram354 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_20_gram354_checked : box12112_20_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram354_run (by decide +kernel)

def box12112_20_gram352 : Tree 12 := .split 60 0xb3879286a8b576b3b8738673b563b263b832b532b387538676b3b8738673b263b8326532b38776b3b873b263b832b387b873b263b832b387b873b263a052b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b0638063b37286326132 2 8 (-104582511931713) box12112_20_gram353 box12112_20_gram354
private theorem box12112_20_gram352_checked : box12112_20_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram352_run box12112_20_gram352_left_eq box12112_20_gram352_right_eq box12112_20_gram353_checked box12112_20_gram354_checked

def box12112_20_gram348 : Tree 12 := .split 38 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2635082b37281525132b276b16592837283506353829362516261326032503292712130 3 6 (-41812760623445) box12112_20_gram349 box12112_20_gram352
private theorem box12112_20_gram348_checked : box12112_20_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram348_run box12112_20_gram348_left_eq box12112_20_gram348_right_eq box12112_20_gram349_checked box12112_20_gram352_checked

def box12112_20_gram346 : Tree 12 := .split 3 0x768372838632 2 3 (40489558483667) box12112_20_gram347 box12112_20_gram348
private theorem box12112_20_gram346_checked : box12112_20_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram346_run box12112_20_gram346_left_eq box12112_20_gram346_right_eq box12112_20_gram347_checked box12112_20_gram348_checked

private def box12112_20_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram345_right.bind (run row12112Orientation.signs 32 0x82b682b3b283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b832b387b873b832b376b276768372838632))).map Grid.toRows)
private def box12112_20_gram355_run0 : Option (Grid 12) := box12112_20_gram355_run0Rows.map Grid.ofRows
private theorem box12112_20_gram355_run0_eq : (box12112_20_gram345_right.bind (run row12112Orientation.signs 32 0x82b682b3b283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b832b387b873b832b376b276768372838632)) = box12112_20_gram355_run0 := by decide +kernel

private theorem box12112_20_gram355_run : box12112_20_gram345_right.bind (run row12112Orientation.signs 32 0x82b682b3b283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b832b387b873b832b376b276768372838632) = box12112_20_gram355_run0 :=
  box12112_20_gram355_run0_eq

def box12112_20_gram355 : Tree 12 := .close 32 0x82b682b3b283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b832b387b873b832b376b276768372838632
private theorem box12112_20_gram355_checked : box12112_20_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram355_run (by decide +kernel)

def box12112_20_gram345 : Tree 12 := .split 3 0x865265326130 2 8 (-93128684350647) box12112_20_gram346 box12112_20_gram355
private theorem box12112_20_gram345_checked : box12112_20_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram345_run box12112_20_gram345_left_eq box12112_20_gram345_right_eq box12112_20_gram346_checked box12112_20_gram355_checked

def box12112_20_gram331 : Tree 12 := .split 3 0x865265326032 3 6 (-53692747327481) box12112_20_gram332 box12112_20_gram345
theorem box12112_20_gram331_checked : box12112_20_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram330_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram331_run box12112_20_gram331_left_eq box12112_20_gram331_right_eq box12112_20_gram332_checked box12112_20_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
