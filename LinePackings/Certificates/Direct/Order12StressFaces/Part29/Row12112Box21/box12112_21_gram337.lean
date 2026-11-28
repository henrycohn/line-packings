module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram336_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_21_gram337_run0 : Option (Grid 12) := box12112_21_gram337_run0Rows.map Grid.ofRows
private theorem box12112_21_gram337_run0_eq : (box12112_21_gram336_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_21_gram337_run0 := by decide +kernel

private theorem box12112_21_gram337_run : box12112_21_gram336_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_21_gram337_run0 :=
  box12112_21_gram337_run0_eq

private def box12112_21_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram337_run0 0 0 3 6 (-53188228579910) false).map Grid.toRows)
private def box12112_21_gram337_left : Option (Grid 12) := box12112_21_gram337_leftRows.map Grid.ofRows
private theorem box12112_21_gram337_left_eq : splitChild? row12112Orientation.signs box12112_21_gram337_run0 0 0 3 6 (-53188228579910) false = box12112_21_gram337_left := by decide +kernel

private def box12112_21_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram337_run0 0 0 3 6 (-53188228579910) true).map Grid.toRows)
private def box12112_21_gram337_right : Option (Grid 12) := box12112_21_gram337_rightRows.map Grid.ofRows
private theorem box12112_21_gram337_right_eq : splitChild? row12112Orientation.signs box12112_21_gram337_run0 0 0 3 6 (-53188228579910) true = box12112_21_gram337_right := by decide +kernel

private def box12112_21_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram337_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_21_gram338_run0 : Option (Grid 12) := box12112_21_gram338_run0Rows.map Grid.ofRows
private theorem box12112_21_gram338_run0_eq : (box12112_21_gram337_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_21_gram338_run0 := by decide +kernel

private theorem box12112_21_gram338_run : box12112_21_gram337_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_21_gram338_run0 :=
  box12112_21_gram338_run0_eq

private def box12112_21_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram338_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram338_left : Option (Grid 12) := box12112_21_gram338_leftRows.map Grid.ofRows
private theorem box12112_21_gram338_left_eq : splitChild? row12112Orientation.signs box12112_21_gram338_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram338_left := by decide +kernel

private def box12112_21_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram338_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram338_right : Option (Grid 12) := box12112_21_gram338_rightRows.map Grid.ofRows
private theorem box12112_21_gram338_right_eq : splitChild? row12112Orientation.signs box12112_21_gram338_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram338_right := by decide +kernel

private def box12112_21_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram338_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram339_run0 : Option (Grid 12) := box12112_21_gram339_run0Rows.map Grid.ofRows
private theorem box12112_21_gram339_run0_eq : (box12112_21_gram338_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram339_run0 := by decide +kernel

private theorem box12112_21_gram339_run : box12112_21_gram338_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram339_run0 :=
  box12112_21_gram339_run0_eq

private def box12112_21_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram339_run0 0 0 2 3 (41000401721159) false).map Grid.toRows)
private def box12112_21_gram339_left : Option (Grid 12) := box12112_21_gram339_leftRows.map Grid.ofRows
private theorem box12112_21_gram339_left_eq : splitChild? row12112Orientation.signs box12112_21_gram339_run0 0 0 2 3 (41000401721159) false = box12112_21_gram339_left := by decide +kernel

private def box12112_21_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram339_run0 0 0 2 3 (41000401721159) true).map Grid.toRows)
private def box12112_21_gram339_right : Option (Grid 12) := box12112_21_gram339_rightRows.map Grid.ofRows
private theorem box12112_21_gram339_right_eq : splitChild? row12112Orientation.signs box12112_21_gram339_run0 0 0 2 3 (41000401721159) true = box12112_21_gram339_right := by decide +kernel

private def box12112_21_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram339_left.bind (run row12112Orientation.signs 28 0x4296843140316480431084314031423143104296403164804310843140314310403192634381928393628132928681638632613260322130))).map Grid.toRows)
private def box12112_21_gram340_run0 : Option (Grid 12) := box12112_21_gram340_run0Rows.map Grid.ofRows
private theorem box12112_21_gram340_run0_eq : (box12112_21_gram339_left.bind (run row12112Orientation.signs 28 0x4296843140316480431084314031423143104296403164804310843140314310403192634381928393628132928681638632613260322130)) = box12112_21_gram340_run0 := by decide +kernel

private theorem box12112_21_gram340_run : box12112_21_gram339_left.bind (run row12112Orientation.signs 28 0x4296843140316480431084314031423143104296403164804310843140314310403192634381928393628132928681638632613260322130) = box12112_21_gram340_run0 :=
  box12112_21_gram340_run0_eq

private def box12112_21_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram340_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram340_left : Option (Grid 12) := box12112_21_gram340_leftRows.map Grid.ofRows
private theorem box12112_21_gram340_left_eq : splitChild? row12112Orientation.signs box12112_21_gram340_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram340_left := by decide +kernel

private def box12112_21_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram340_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram340_right : Option (Grid 12) := box12112_21_gram340_rightRows.map Grid.ofRows
private theorem box12112_21_gram340_right_eq : splitChild? row12112Orientation.signs box12112_21_gram340_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram340_right := by decide +kernel

private def box12112_21_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram340_left.bind (run row12112Orientation.signs 18 0x864343828432843143964263648142818431432142636481432142639362613264804310))).map Grid.toRows)
private def box12112_21_gram341_run0 : Option (Grid 12) := box12112_21_gram341_run0Rows.map Grid.ofRows
private theorem box12112_21_gram341_run0_eq : (box12112_21_gram340_left.bind (run row12112Orientation.signs 18 0x864343828432843143964263648142818431432142636481432142639362613264804310)) = box12112_21_gram341_run0 := by decide +kernel

private theorem box12112_21_gram341_run : box12112_21_gram340_left.bind (run row12112Orientation.signs 18 0x864343828432843143964263648142818431432142636481432142639362613264804310) = box12112_21_gram341_run0 :=
  box12112_21_gram341_run0_eq

def box12112_21_gram341 : Tree 12 := .close 18 0x864343828432843143964263648142818431432142636481432142639362613264804310
private theorem box12112_21_gram341_checked : box12112_21_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram341_run (by decide +kernel)

private def box12112_21_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram340_right.bind (run row12112Orientation.signs 12 0x816464838463438242818431432142634321426386326132))).map Grid.toRows)
private def box12112_21_gram342_run0 : Option (Grid 12) := box12112_21_gram342_run0Rows.map Grid.ofRows
private theorem box12112_21_gram342_run0_eq : (box12112_21_gram340_right.bind (run row12112Orientation.signs 12 0x816464838463438242818431432142634321426386326132)) = box12112_21_gram342_run0 := by decide +kernel

private theorem box12112_21_gram342_run : box12112_21_gram340_right.bind (run row12112Orientation.signs 12 0x816464838463438242818431432142634321426386326132) = box12112_21_gram342_run0 :=
  box12112_21_gram342_run0_eq

def box12112_21_gram342 : Tree 12 := .close 12 0x816464838463438242818431432142634321426386326132
private theorem box12112_21_gram342_checked : box12112_21_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram342_run (by decide +kernel)

def box12112_21_gram340 : Tree 12 := .split 28 0x4296843140316480431084314031423143104296403164804310843140314310403192634381928393628132928681638632613260322130 3 6 (-65053678884214) box12112_21_gram341 box12112_21_gram342
private theorem box12112_21_gram340_checked : box12112_21_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram339_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram340_run box12112_21_gram340_left_eq box12112_21_gram340_right_eq box12112_21_gram341_checked box12112_21_gram342_checked

private def box12112_21_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram339_right.bind (run row12112Orientation.signs 9 0x928351635382936251626132513292712130))).map Grid.toRows)
private def box12112_21_gram343_run0 : Option (Grid 12) := box12112_21_gram343_run0Rows.map Grid.ofRows
private theorem box12112_21_gram343_run0_eq : (box12112_21_gram339_right.bind (run row12112Orientation.signs 9 0x928351635382936251626132513292712130)) = box12112_21_gram343_run0 := by decide +kernel

private theorem box12112_21_gram343_run : box12112_21_gram339_right.bind (run row12112Orientation.signs 9 0x928351635382936251626132513292712130) = box12112_21_gram343_run0 :=
  box12112_21_gram343_run0_eq

private def box12112_21_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram343_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram343_left : Option (Grid 12) := box12112_21_gram343_leftRows.map Grid.ofRows
private theorem box12112_21_gram343_left_eq : splitChild? row12112Orientation.signs box12112_21_gram343_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram343_left := by decide +kernel

private def box12112_21_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram343_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram343_right : Option (Grid 12) := box12112_21_gram343_rightRows.map Grid.ofRows
private theorem box12112_21_gram343_right_eq : splitChild? row12112Orientation.signs box12112_21_gram343_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram343_right := by decide +kernel

private def box12112_21_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram343_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532))).map Grid.toRows)
private def box12112_21_gram344_run0 : Option (Grid 12) := box12112_21_gram344_run0Rows.map Grid.ofRows
private theorem box12112_21_gram344_run0_eq : (box12112_21_gram343_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532)) = box12112_21_gram344_run0 := by decide +kernel

private theorem box12112_21_gram344_run : box12112_21_gram343_left.bind (run row12112Orientation.signs 11 0x98628652659882969286928595639562936286326532) = box12112_21_gram344_run0 :=
  box12112_21_gram344_run0_eq

def box12112_21_gram344 : Tree 12 := .close 11 0x98628652659882969286928595639562936286326532
private theorem box12112_21_gram344_checked : box12112_21_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram344_run (by decide +kernel)

private def box12112_21_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram343_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_21_gram345_run0 : Option (Grid 12) := box12112_21_gram345_run0Rows.map Grid.ofRows
private theorem box12112_21_gram345_run0_eq : (box12112_21_gram343_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_21_gram345_run0 := by decide +kernel

private theorem box12112_21_gram345_run : box12112_21_gram343_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_21_gram345_run0 :=
  box12112_21_gram345_run0_eq

private def box12112_21_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram345_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram345_left : Option (Grid 12) := box12112_21_gram345_leftRows.map Grid.ofRows
private theorem box12112_21_gram345_left_eq : splitChild? row12112Orientation.signs box12112_21_gram345_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram345_left := by decide +kernel

private def box12112_21_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram345_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram345_right : Option (Grid 12) := box12112_21_gram345_rightRows.map Grid.ofRows
private theorem box12112_21_gram345_right_eq : splitChild? row12112Orientation.signs box12112_21_gram345_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram345_right := by decide +kernel

private def box12112_21_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram345_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632))).map Grid.toRows)
private def box12112_21_gram346_run0 : Option (Grid 12) := box12112_21_gram346_run0Rows.map Grid.ofRows
private theorem box12112_21_gram346_run0_eq : (box12112_21_gram345_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632)) = box12112_21_gram346_run0 := by decide +kernel

private theorem box12112_21_gram346_run : box12112_21_gram345_left.bind (run row12112Orientation.signs 8 0x82969286928595639582658253828632) = box12112_21_gram346_run0 :=
  box12112_21_gram346_run0_eq

def box12112_21_gram346 : Tree 12 := .close 8 0x82969286928595639582658253828632
private theorem box12112_21_gram346_checked : box12112_21_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram346_run (by decide +kernel)

private def box12112_21_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram345_right.bind (run row12112Orientation.signs 16 0x6194648284524231918243814251549692864285956395826582518286328132))).map Grid.toRows)
private def box12112_21_gram347_run0 : Option (Grid 12) := box12112_21_gram347_run0Rows.map Grid.ofRows
private theorem box12112_21_gram347_run0_eq : (box12112_21_gram345_right.bind (run row12112Orientation.signs 16 0x6194648284524231918243814251549692864285956395826582518286328132)) = box12112_21_gram347_run0 := by decide +kernel

private theorem box12112_21_gram347_run : box12112_21_gram345_right.bind (run row12112Orientation.signs 16 0x6194648284524231918243814251549692864285956395826582518286328132) = box12112_21_gram347_run0 :=
  box12112_21_gram347_run0_eq

def box12112_21_gram347 : Tree 12 := .close 16 0x6194648284524231918243814251549692864285956395826582518286328132
private theorem box12112_21_gram347_checked : box12112_21_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram347_run (by decide +kernel)

def box12112_21_gram345 : Tree 12 := .split 1 0x6532 2 8 (-104969822908417) box12112_21_gram346 box12112_21_gram347
private theorem box12112_21_gram345_checked : box12112_21_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram345_run box12112_21_gram345_left_eq box12112_21_gram345_right_eq box12112_21_gram346_checked box12112_21_gram347_checked

def box12112_21_gram343 : Tree 12 := .split 9 0x928351635382936251626132513292712130 3 6 (-65053678884214) box12112_21_gram344 box12112_21_gram345
private theorem box12112_21_gram343_checked : box12112_21_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram339_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram343_run box12112_21_gram343_left_eq box12112_21_gram343_right_eq box12112_21_gram344_checked box12112_21_gram345_checked

def box12112_21_gram339 : Tree 12 := .split 1 0x7283 2 3 (41000401721159) box12112_21_gram340 box12112_21_gram343
private theorem box12112_21_gram339_checked : box12112_21_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram338_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram339_run box12112_21_gram339_left_eq box12112_21_gram339_right_eq box12112_21_gram340_checked box12112_21_gram343_checked

private def box12112_21_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram338_right.bind (run row12112Orientation.signs 4 0x9286863242858652))).map Grid.toRows)
private def box12112_21_gram348_run0 : Option (Grid 12) := box12112_21_gram348_run0Rows.map Grid.ofRows
private theorem box12112_21_gram348_run0_eq : (box12112_21_gram338_right.bind (run row12112Orientation.signs 4 0x9286863242858652)) = box12112_21_gram348_run0 := by decide +kernel

private theorem box12112_21_gram348_run : box12112_21_gram338_right.bind (run row12112Orientation.signs 4 0x9286863242858652) = box12112_21_gram348_run0 :=
  box12112_21_gram348_run0_eq

private def box12112_21_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram348_run0 0 0 2 3 (41000401721159) false).map Grid.toRows)
private def box12112_21_gram348_left : Option (Grid 12) := box12112_21_gram348_leftRows.map Grid.ofRows
private theorem box12112_21_gram348_left_eq : splitChild? row12112Orientation.signs box12112_21_gram348_run0 0 0 2 3 (41000401721159) false = box12112_21_gram348_left := by decide +kernel

private def box12112_21_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram348_run0 0 0 2 3 (41000401721159) true).map Grid.toRows)
private def box12112_21_gram348_right : Option (Grid 12) := box12112_21_gram348_rightRows.map Grid.ofRows
private theorem box12112_21_gram348_right_eq : splitChild? row12112Orientation.signs box12112_21_gram348_run0 0 0 2 3 (41000401721159) true = box12112_21_gram348_right := by decide +kernel

private def box12112_21_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram348_left.bind (run row12112Orientation.signs 24 0x864384326481864184314231648043104031431043814031813261324381218042989283816360829362863261322130))).map Grid.toRows)
private def box12112_21_gram349_run0 : Option (Grid 12) := box12112_21_gram349_run0Rows.map Grid.ofRows
private theorem box12112_21_gram349_run0_eq : (box12112_21_gram348_left.bind (run row12112Orientation.signs 24 0x864384326481864184314231648043104031431043814031813261324381218042989283816360829362863261322130)) = box12112_21_gram349_run0 := by decide +kernel

private theorem box12112_21_gram349_run : box12112_21_gram348_left.bind (run row12112Orientation.signs 24 0x864384326481864184314231648043104031431043814031813261324381218042989283816360829362863261322130) = box12112_21_gram349_run0 :=
  box12112_21_gram349_run0_eq

def box12112_21_gram349 : Tree 12 := .close 24 0x864384326481864184314231648043104031431043814031813261324381218042989283816360829362863261322130
private theorem box12112_21_gram349_checked : box12112_21_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram349_run (by decide +kernel)

private def box12112_21_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram348_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_21_gram350_run0 : Option (Grid 12) := box12112_21_gram350_run0Rows.map Grid.ofRows
private theorem box12112_21_gram350_run0_eq : (box12112_21_gram348_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_21_gram350_run0 := by decide +kernel

private theorem box12112_21_gram350_run : box12112_21_gram348_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_21_gram350_run0 :=
  box12112_21_gram350_run0_eq

def box12112_21_gram350 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_21_gram350_checked : box12112_21_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram350_run (by decide +kernel)

def box12112_21_gram348 : Tree 12 := .split 4 0x9286863242858652 2 3 (41000401721159) box12112_21_gram349 box12112_21_gram350
private theorem box12112_21_gram348_checked : box12112_21_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram348_run box12112_21_gram348_left_eq box12112_21_gram348_right_eq box12112_21_gram349_checked box12112_21_gram350_checked

def box12112_21_gram338 : Tree 12 := .split 2 0x61306032 2 8 (-93538505663266) box12112_21_gram339 box12112_21_gram348
private theorem box12112_21_gram338_checked : box12112_21_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram338_run box12112_21_gram338_left_eq box12112_21_gram338_right_eq box12112_21_gram339_checked box12112_21_gram348_checked

private def box12112_21_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram337_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_21_gram351_run0 : Option (Grid 12) := box12112_21_gram351_run0Rows.map Grid.ofRows
private theorem box12112_21_gram351_run0_eq : (box12112_21_gram337_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_21_gram351_run0 := by decide +kernel

private theorem box12112_21_gram351_run : box12112_21_gram337_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_21_gram351_run0 :=
  box12112_21_gram351_run0_eq

private def box12112_21_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram351_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram351_left : Option (Grid 12) := box12112_21_gram351_leftRows.map Grid.ofRows
private theorem box12112_21_gram351_left_eq : splitChild? row12112Orientation.signs box12112_21_gram351_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram351_left := by decide +kernel

private def box12112_21_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram351_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram351_right : Option (Grid 12) := box12112_21_gram351_rightRows.map Grid.ofRows
private theorem box12112_21_gram351_right_eq : splitChild? row12112Orientation.signs box12112_21_gram351_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram351_right := by decide +kernel

private def box12112_21_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram351_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram352_run0 : Option (Grid 12) := box12112_21_gram352_run0Rows.map Grid.ofRows
private theorem box12112_21_gram352_run0_eq : (box12112_21_gram351_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram352_run0 := by decide +kernel

private theorem box12112_21_gram352_run : box12112_21_gram351_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram352_run0 :=
  box12112_21_gram352_run0_eq

private def box12112_21_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram352_run0 0 0 2 3 (41000401721159) false).map Grid.toRows)
private def box12112_21_gram352_left : Option (Grid 12) := box12112_21_gram352_leftRows.map Grid.ofRows
private theorem box12112_21_gram352_left_eq : splitChild? row12112Orientation.signs box12112_21_gram352_run0 0 0 2 3 (41000401721159) false = box12112_21_gram352_left := by decide +kernel

private def box12112_21_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram352_run0 0 0 2 3 (41000401721159) true).map Grid.toRows)
private def box12112_21_gram352_right : Option (Grid 12) := box12112_21_gram352_rightRows.map Grid.ofRows
private theorem box12112_21_gram352_right_eq : splitChild? row12112Orientation.signs box12112_21_gram352_run0 0 0 2 3 (41000401721159) true = box12112_21_gram352_right := by decide +kernel

private def box12112_21_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram352_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b3875386b873b263b83265324031b387b873b263b83243814298b3879283b873b173b863b263b372936281329286b276768372838163538251628632613260322130))).map Grid.toRows)
private def box12112_21_gram353_run0 : Option (Grid 12) := box12112_21_gram353_run0Rows.map Grid.ofRows
private theorem box12112_21_gram353_run0_eq : (box12112_21_gram352_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b3875386b873b263b83265324031b387b873b263b83243814298b3879283b873b173b863b263b372936281329286b276768372838163538251628632613260322130)) = box12112_21_gram353_run0 := by decide +kernel

private def box12112_21_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram353_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b387))).map Grid.toRows)
private def box12112_21_gram353_run32 : Option (Grid 12) := box12112_21_gram353_run32Rows.map Grid.ofRows
private theorem box12112_21_gram353_run32_eq : (box12112_21_gram353_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b387)) = box12112_21_gram353_run32 := by decide +kernel

private def box12112_21_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram353_run32.bind (run row12112Orientation.signs 10 0xb1a4a154b4635463645343b26532b13251324251))).map Grid.toRows)
private def box12112_21_gram353_run64 : Option (Grid 12) := box12112_21_gram353_run64Rows.map Grid.ofRows
private theorem box12112_21_gram353_run64_eq : (box12112_21_gram353_run32.bind (run row12112Orientation.signs 10 0xb1a4a154b4635463645343b26532b13251324251)) = box12112_21_gram353_run64 := by decide +kernel

private theorem box12112_21_gram353_run : box12112_21_gram352_left.bind (run row12112Orientation.signs 74 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b3875386b873b263b83265324031b387b873b263b83243814298b3879283b873b173b863b263b372936281329286b276768372838163538251628632613260322130) = box12112_21_gram353_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b3875386b873b263b83265324031b387b873b263b83243814298b3879283b873b173b863b263b372936281329286b276768372838163538251628632613260322130 box12112_21_gram353_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b387 box12112_21_gram353_run32_eq (box12112_21_gram353_run64_eq))

def box12112_21_gram353 : Tree 12 := .close 74 0xb1a4a154b4635463645343b26532b13251324251432154bab38742965386928686b3b873b273b2635163b453b832b53265326480431054bab387538686b3b873b273b563b263b8326532b432843140314310b3875386b873b263b83265324031b387b873b263b83243814298b3879283b873b173b863b263b372936281329286b276768372838163538251628632613260322130
private theorem box12112_21_gram353_checked : box12112_21_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram353_run (by decide +kernel)

private def box12112_21_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram352_right.bind (run row12112Orientation.signs 5 0xb1625162613292712130))).map Grid.toRows)
private def box12112_21_gram354_run0 : Option (Grid 12) := box12112_21_gram354_run0Rows.map Grid.ofRows
private theorem box12112_21_gram354_run0_eq : (box12112_21_gram352_right.bind (run row12112Orientation.signs 5 0xb1625162613292712130)) = box12112_21_gram354_run0 := by decide +kernel

private theorem box12112_21_gram354_run : box12112_21_gram352_right.bind (run row12112Orientation.signs 5 0xb1625162613292712130) = box12112_21_gram354_run0 :=
  box12112_21_gram354_run0_eq

private def box12112_21_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram354_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram354_left : Option (Grid 12) := box12112_21_gram354_leftRows.map Grid.ofRows
private theorem box12112_21_gram354_left_eq : splitChild? row12112Orientation.signs box12112_21_gram354_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram354_left := by decide +kernel

private def box12112_21_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram354_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram354_right : Option (Grid 12) := box12112_21_gram354_rightRows.map Grid.ofRows
private theorem box12112_21_gram354_right_eq : splitChild? row12112Orientation.signs box12112_21_gram354_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram354_right := by decide +kernel

private def box12112_21_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram354_left.bind (run row12112Orientation.signs 6 0xb37676839362863265326032))).map Grid.toRows)
private def box12112_21_gram355_run0 : Option (Grid 12) := box12112_21_gram355_run0Rows.map Grid.ofRows
private theorem box12112_21_gram355_run0_eq : (box12112_21_gram354_left.bind (run row12112Orientation.signs 6 0xb37676839362863265326032)) = box12112_21_gram355_run0 := by decide +kernel

private theorem box12112_21_gram355_run : box12112_21_gram354_left.bind (run row12112Orientation.signs 6 0xb37676839362863265326032) = box12112_21_gram355_run0 :=
  box12112_21_gram355_run0_eq

private def box12112_21_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram355_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram355_left : Option (Grid 12) := box12112_21_gram355_leftRows.map Grid.ofRows
private theorem box12112_21_gram355_left_eq : splitChild? row12112Orientation.signs box12112_21_gram355_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram355_left := by decide +kernel

private def box12112_21_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram355_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram355_right : Option (Grid 12) := box12112_21_gram355_rightRows.map Grid.ofRows
private theorem box12112_21_gram355_right_eq : splitChild? row12112Orientation.signs box12112_21_gram355_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram355_right := by decide +kernel

private def box12112_21_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram355_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b263b372a9859563b2639582b3729362928692837283b263658253828632))).map Grid.toRows)
private def box12112_21_gram356_run0 : Option (Grid 12) := box12112_21_gram356_run0Rows.map Grid.ofRows
private theorem box12112_21_gram356_run0_eq : (box12112_21_gram355_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b263b372a9859563b2639582b3729362928692837283b263658253828632)) = box12112_21_gram356_run0 := by decide +kernel

private theorem box12112_21_gram356_run : box12112_21_gram355_left.bind (run row12112Orientation.signs 20 0xb372b263b372b263b372b263b372a9859563b2639582b3729362928692837283b263658253828632) = box12112_21_gram356_run0 :=
  box12112_21_gram356_run0_eq

private def box12112_21_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram356_run0 0 0 2 3 (49025301485559) false).map Grid.toRows)
private def box12112_21_gram356_left : Option (Grid 12) := box12112_21_gram356_leftRows.map Grid.ofRows
private theorem box12112_21_gram356_left_eq : splitChild? row12112Orientation.signs box12112_21_gram356_run0 0 0 2 3 (49025301485559) false = box12112_21_gram356_left := by decide +kernel

private def box12112_21_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram356_run0 0 0 2 3 (49025301485559) true).map Grid.toRows)
private def box12112_21_gram356_right : Option (Grid 12) := box12112_21_gram356_rightRows.map Grid.ofRows
private theorem box12112_21_gram356_right_eq : splitChild? row12112Orientation.signs box12112_21_gram356_run0 0 0 2 3 (49025301485559) true = box12112_21_gram356_right := by decide +kernel

private def box12112_21_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram356_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130))).map Grid.toRows)
private def box12112_21_gram357_run0 : Option (Grid 12) := box12112_21_gram357_run0Rows.map Grid.ofRows
private theorem box12112_21_gram357_run0_eq : (box12112_21_gram356_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130)) = box12112_21_gram357_run0 := by decide +kernel

private theorem box12112_21_gram357_run : box12112_21_gram356_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382918251826532b132813251322130) = box12112_21_gram357_run0 :=
  box12112_21_gram357_run0_eq

def box12112_21_gram357 : Tree 12 := .close 11 0xb1a5a194b5635382918251826532b132813251322130
private theorem box12112_21_gram357_checked : box12112_21_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram357_run (by decide +kernel)

private def box12112_21_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram356_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_21_gram358_run0 : Option (Grid 12) := box12112_21_gram358_run0Rows.map Grid.ofRows
private theorem box12112_21_gram358_run0_eq : (box12112_21_gram356_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_21_gram358_run0 := by decide +kernel

private theorem box12112_21_gram358_run : box12112_21_gram356_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_21_gram358_run0 :=
  box12112_21_gram358_run0_eq

def box12112_21_gram358 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_21_gram358_checked : box12112_21_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram358_run (by decide +kernel)

def box12112_21_gram356 : Tree 12 := .split 20 0xb372b263b372b263b372b263b372a9859563b2639582b3729362928692837283b263658253828632 2 3 (49025301485559) box12112_21_gram357 box12112_21_gram358
private theorem box12112_21_gram356_checked : box12112_21_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram356_run box12112_21_gram356_left_eq box12112_21_gram356_right_eq box12112_21_gram357_checked box12112_21_gram358_checked

private def box12112_21_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram355_right.bind (run row12112Orientation.signs 14 0x86418431862143214310429661946480403143819283918281328032))).map Grid.toRows)
private def box12112_21_gram359_run0 : Option (Grid 12) := box12112_21_gram359_run0Rows.map Grid.ofRows
private theorem box12112_21_gram359_run0_eq : (box12112_21_gram355_right.bind (run row12112Orientation.signs 14 0x86418431862143214310429661946480403143819283918281328032)) = box12112_21_gram359_run0 := by decide +kernel

private theorem box12112_21_gram359_run : box12112_21_gram355_right.bind (run row12112Orientation.signs 14 0x86418431862143214310429661946480403143819283918281328032) = box12112_21_gram359_run0 :=
  box12112_21_gram359_run0_eq

def box12112_21_gram359 : Tree 12 := .close 14 0x86418431862143214310429661946480403143819283918281328032
private theorem box12112_21_gram359_checked : box12112_21_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram359_run (by decide +kernel)

def box12112_21_gram355 : Tree 12 := .split 6 0xb37676839362863265326032 2 8 (-104969822908417) box12112_21_gram356 box12112_21_gram359
private theorem box12112_21_gram355_checked : box12112_21_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram355_run box12112_21_gram355_left_eq box12112_21_gram355_right_eq box12112_21_gram356_checked box12112_21_gram359_checked

private def box12112_21_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram354_right.bind (run row12112Orientation.signs 4 0xb276768386326132))).map Grid.toRows)
private def box12112_21_gram360_run0 : Option (Grid 12) := box12112_21_gram360_run0Rows.map Grid.ofRows
private theorem box12112_21_gram360_run0_eq : (box12112_21_gram354_right.bind (run row12112Orientation.signs 4 0xb276768386326132)) = box12112_21_gram360_run0 := by decide +kernel

private theorem box12112_21_gram360_run : box12112_21_gram354_right.bind (run row12112Orientation.signs 4 0xb276768386326132) = box12112_21_gram360_run0 :=
  box12112_21_gram360_run0_eq

private def box12112_21_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram360_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram360_left : Option (Grid 12) := box12112_21_gram360_leftRows.map Grid.ofRows
private theorem box12112_21_gram360_left_eq : splitChild? row12112Orientation.signs box12112_21_gram360_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram360_left := by decide +kernel

private def box12112_21_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram360_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram360_right : Option (Grid 12) := box12112_21_gram360_rightRows.map Grid.ofRows
private theorem box12112_21_gram360_right_eq : splitChild? row12112Orientation.signs box12112_21_gram360_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram360_right := by decide +kernel

private def box12112_21_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram360_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b832b263b372b263b372653272835382))).map Grid.toRows)
private def box12112_21_gram361_run0 : Option (Grid 12) := box12112_21_gram361_run0Rows.map Grid.ofRows
private theorem box12112_21_gram361_run0_eq : (box12112_21_gram360_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b832b263b372b263b372653272835382)) = box12112_21_gram361_run0 := by decide +kernel

private theorem box12112_21_gram361_run : box12112_21_gram360_left.bind (run row12112Orientation.signs 14 0xa285a8b5b873b563b263b372b832b263b372b263b372653272835382) = box12112_21_gram361_run0 :=
  box12112_21_gram361_run0_eq

private def box12112_21_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram361_run0 0 0 2 3 (49025301485559) false).map Grid.toRows)
private def box12112_21_gram361_left : Option (Grid 12) := box12112_21_gram361_leftRows.map Grid.ofRows
private theorem box12112_21_gram361_left_eq : splitChild? row12112Orientation.signs box12112_21_gram361_run0 0 0 2 3 (49025301485559) false = box12112_21_gram361_left := by decide +kernel

private def box12112_21_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram361_run0 0 0 2 3 (49025301485559) true).map Grid.toRows)
private def box12112_21_gram361_right : Option (Grid 12) := box12112_21_gram361_rightRows.map Grid.ofRows
private theorem box12112_21_gram361_right_eq : splitChild? row12112Orientation.signs box12112_21_gram361_run0 0 0 2 3 (49025301485559) true = box12112_21_gram361_right := by decide +kernel

private def box12112_21_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram361_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b26353825182b372a15265328132713251322130))).map Grid.toRows)
private def box12112_21_gram362_run0 : Option (Grid 12) := box12112_21_gram362_run0Rows.map Grid.ofRows
private theorem box12112_21_gram362_run0_eq : (box12112_21_gram361_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b26353825182b372a15265328132713251322130)) = box12112_21_gram362_run0 := by decide +kernel

private theorem box12112_21_gram362_run : box12112_21_gram361_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b26353825182b372a15265328132713251322130) = box12112_21_gram362_run0 :=
  box12112_21_gram362_run0_eq

def box12112_21_gram362 : Tree 12 := .close 14 0x21b7b1a57283b563b26353825182b372a15265328132713251322130
private theorem box12112_21_gram362_checked : box12112_21_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram362_run (by decide +kernel)

private def box12112_21_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram361_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b56391825182b372a1528132713251322130))).map Grid.toRows)
private def box12112_21_gram363_run0 : Option (Grid 12) := box12112_21_gram363_run0Rows.map Grid.ofRows
private theorem box12112_21_gram363_run0_eq : (box12112_21_gram361_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b56391825182b372a1528132713251322130)) = box12112_21_gram363_run0 := by decide +kernel

private theorem box12112_21_gram363_run : box12112_21_gram361_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b56391825182b372a1528132713251322130) = box12112_21_gram363_run0 :=
  box12112_21_gram363_run0_eq

def box12112_21_gram363 : Tree 12 := .close 12 0x21b7b1a5a194b56391825182b372a1528132713251322130
private theorem box12112_21_gram363_checked : box12112_21_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram363_run (by decide +kernel)

def box12112_21_gram361 : Tree 12 := .split 14 0xa285a8b5b873b563b263b372b832b263b372b263b372653272835382 2 3 (49025301485559) box12112_21_gram362 box12112_21_gram363
private theorem box12112_21_gram361_checked : box12112_21_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram361_run box12112_21_gram361_left_eq box12112_21_gram361_right_eq box12112_21_gram362_checked box12112_21_gram363_checked

private def box12112_21_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram360_right.bind (run row12112Orientation.signs 9 0x432143984298928642859362846186328132))).map Grid.toRows)
private def box12112_21_gram364_run0 : Option (Grid 12) := box12112_21_gram364_run0Rows.map Grid.ofRows
private theorem box12112_21_gram364_run0_eq : (box12112_21_gram360_right.bind (run row12112Orientation.signs 9 0x432143984298928642859362846186328132)) = box12112_21_gram364_run0 := by decide +kernel

private theorem box12112_21_gram364_run : box12112_21_gram360_right.bind (run row12112Orientation.signs 9 0x432143984298928642859362846186328132) = box12112_21_gram364_run0 :=
  box12112_21_gram364_run0_eq

def box12112_21_gram364 : Tree 12 := .close 9 0x432143984298928642859362846186328132
private theorem box12112_21_gram364_checked : box12112_21_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram364_run (by decide +kernel)

def box12112_21_gram360 : Tree 12 := .split 4 0xb276768386326132 2 8 (-104969822908417) box12112_21_gram361 box12112_21_gram364
private theorem box12112_21_gram360_checked : box12112_21_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram360_run box12112_21_gram360_left_eq box12112_21_gram360_right_eq box12112_21_gram361_checked box12112_21_gram364_checked

def box12112_21_gram354 : Tree 12 := .split 5 0xb1625162613292712130 3 6 (-41322778275606) box12112_21_gram355 box12112_21_gram360
private theorem box12112_21_gram354_checked : box12112_21_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram354_run box12112_21_gram354_left_eq box12112_21_gram354_right_eq box12112_21_gram355_checked box12112_21_gram360_checked

def box12112_21_gram352 : Tree 12 := .split 1 0x7283 2 3 (41000401721159) box12112_21_gram353 box12112_21_gram354
private theorem box12112_21_gram352_checked : box12112_21_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram352_run box12112_21_gram352_left_eq box12112_21_gram352_right_eq box12112_21_gram353_checked box12112_21_gram354_checked

private def box12112_21_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram351_right.bind (run row12112Orientation.signs 32 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b173b832b387b873b832b3879362b832b387b873b8329286b376b276768372838632))).map Grid.toRows)
private def box12112_21_gram365_run0 : Option (Grid 12) := box12112_21_gram365_run0Rows.map Grid.ofRows
private theorem box12112_21_gram365_run0_eq : (box12112_21_gram351_right.bind (run row12112Orientation.signs 32 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b173b832b387b873b832b3879362b832b387b873b8329286b376b276768372838632)) = box12112_21_gram365_run0 := by decide +kernel

private def box12112_21_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram365_run0.bind (run row12112Orientation.signs 18 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832))).map Grid.toRows)
private def box12112_21_gram365_run32 : Option (Grid 12) := box12112_21_gram365_run32Rows.map Grid.ofRows
private theorem box12112_21_gram365_run32_eq : (box12112_21_gram365_run0.bind (run row12112Orientation.signs 18 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832)) = box12112_21_gram365_run32 := by decide +kernel

private theorem box12112_21_gram365_run : box12112_21_gram351_right.bind (run row12112Orientation.signs 50 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b173b832b387b873b832b3879362b832b387b873b8329286b376b276768372838632) = box12112_21_gram365_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b173b832b387b873b832b3879362b832b387b873b8329286b376b276768372838632 box12112_21_gram365_run0_eq (box12112_21_gram365_run32_eq)

def box12112_21_gram365 : Tree 12 := .close 50 0xb194b98393829182b962b1328132213032b8928686b3b2839283b873b263b387b873b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b173b832b387b873b832b3879362b832b387b873b8329286b376b276768372838632
private theorem box12112_21_gram365_checked : box12112_21_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram365_run (by decide +kernel)

def box12112_21_gram351 : Tree 12 := .split 3 0x865265326130 2 8 (-93538505663266) box12112_21_gram352 box12112_21_gram365
private theorem box12112_21_gram351_checked : box12112_21_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram351_run box12112_21_gram351_left_eq box12112_21_gram351_right_eq box12112_21_gram352_checked box12112_21_gram365_checked

def box12112_21_gram337 : Tree 12 := .split 3 0x865265326032 3 6 (-53188228579910) box12112_21_gram338 box12112_21_gram351
theorem box12112_21_gram337_checked : box12112_21_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram337_run box12112_21_gram337_left_eq box12112_21_gram337_right_eq box12112_21_gram338_checked box12112_21_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
