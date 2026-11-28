module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram181_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_17_gram239_run0 : Option (Grid 12) := box12112_17_gram239_run0Rows.map Grid.ofRows
private theorem box12112_17_gram239_run0_eq : (box12112_17_gram181_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_17_gram239_run0 := by decide +kernel

private theorem box12112_17_gram239_run : box12112_17_gram181_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_17_gram239_run0 :=
  box12112_17_gram239_run0_eq

private def box12112_17_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram239_run0 0 0 3 6 (-7504690975634) false).map Grid.toRows)
private def box12112_17_gram239_left : Option (Grid 12) := box12112_17_gram239_leftRows.map Grid.ofRows
private theorem box12112_17_gram239_left_eq : splitChild? row12112Orientation.signs box12112_17_gram239_run0 0 0 3 6 (-7504690975634) false = box12112_17_gram239_left := by decide +kernel

private def box12112_17_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram239_run0 0 0 3 6 (-7504690975634) true).map Grid.toRows)
private def box12112_17_gram239_right : Option (Grid 12) := box12112_17_gram239_rightRows.map Grid.ofRows
private theorem box12112_17_gram239_right_eq : splitChild? row12112Orientation.signs box12112_17_gram239_run0 0 0 3 6 (-7504690975634) true = box12112_17_gram239_right := by decide +kernel

private def box12112_17_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram239_left.bind (run row12112Orientation.signs 8 0x513251208673b2637263506365326032))).map Grid.toRows)
private def box12112_17_gram240_run0 : Option (Grid 12) := box12112_17_gram240_run0Rows.map Grid.ofRows
private theorem box12112_17_gram240_run0_eq : (box12112_17_gram239_left.bind (run row12112Orientation.signs 8 0x513251208673b2637263506365326032)) = box12112_17_gram240_run0 := by decide +kernel

private theorem box12112_17_gram240_run : box12112_17_gram239_left.bind (run row12112Orientation.signs 8 0x513251208673b2637263506365326032) = box12112_17_gram240_run0 :=
  box12112_17_gram240_run0_eq

private def box12112_17_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram240_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram240_left : Option (Grid 12) := box12112_17_gram240_leftRows.map Grid.ofRows
private theorem box12112_17_gram240_left_eq : splitChild? row12112Orientation.signs box12112_17_gram240_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram240_left := by decide +kernel

private def box12112_17_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram240_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram240_right : Option (Grid 12) := box12112_17_gram240_rightRows.map Grid.ofRows
private theorem box12112_17_gram240_right_eq : splitChild? row12112Orientation.signs box12112_17_gram240_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram240_right := by decide +kernel

private def box12112_17_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram240_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132))).map Grid.toRows)
private def box12112_17_gram241_run0 : Option (Grid 12) := box12112_17_gram241_run0Rows.map Grid.ofRows
private theorem box12112_17_gram241_run0_eq : (box12112_17_gram240_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132)) = box12112_17_gram241_run0 := by decide +kernel

private theorem box12112_17_gram241_run : box12112_17_gram240_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132) = box12112_17_gram241_run0 :=
  box12112_17_gram241_run0_eq

private def box12112_17_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram241_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram241_left : Option (Grid 12) := box12112_17_gram241_leftRows.map Grid.ofRows
private theorem box12112_17_gram241_left_eq : splitChild? row12112Orientation.signs box12112_17_gram241_run0 0 0 2 3 (64011442426672) false = box12112_17_gram241_left := by decide +kernel

private def box12112_17_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram241_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram241_right : Option (Grid 12) := box12112_17_gram241_rightRows.map Grid.ofRows
private theorem box12112_17_gram241_right_eq : splitChild? row12112Orientation.signs box12112_17_gram241_run0 0 0 2 3 (64011442426672) true = box12112_17_gram241_right := by decide +kernel

private def box12112_17_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram241_left.bind (run row12112Orientation.signs 8 0x82969286863292718296728392712130))).map Grid.toRows)
private def box12112_17_gram242_run0 : Option (Grid 12) := box12112_17_gram242_run0Rows.map Grid.ofRows
private theorem box12112_17_gram242_run0_eq : (box12112_17_gram241_left.bind (run row12112Orientation.signs 8 0x82969286863292718296728392712130)) = box12112_17_gram242_run0 := by decide +kernel

private theorem box12112_17_gram242_run : box12112_17_gram241_left.bind (run row12112Orientation.signs 8 0x82969286863292718296728392712130) = box12112_17_gram242_run0 :=
  box12112_17_gram242_run0_eq

def box12112_17_gram242 : Tree 12 := .close 8 0x82969286863292718296728392712130
private theorem box12112_17_gram242_checked : box12112_17_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram242_run (by decide +kernel)

private def box12112_17_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram241_right.bind (run row12112Orientation.signs 10 0x8695956395829382538295628632653292712130))).map Grid.toRows)
private def box12112_17_gram243_run0 : Option (Grid 12) := box12112_17_gram243_run0Rows.map Grid.ofRows
private theorem box12112_17_gram243_run0_eq : (box12112_17_gram241_right.bind (run row12112Orientation.signs 10 0x8695956395829382538295628632653292712130)) = box12112_17_gram243_run0 := by decide +kernel

private theorem box12112_17_gram243_run : box12112_17_gram241_right.bind (run row12112Orientation.signs 10 0x8695956395829382538295628632653292712130) = box12112_17_gram243_run0 :=
  box12112_17_gram243_run0_eq

def box12112_17_gram243 : Tree 12 := .close 10 0x8695956395829382538295628632653292712130
private theorem box12112_17_gram243_checked : box12112_17_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram243_run (by decide +kernel)

def box12112_17_gram241 : Tree 12 := .split 9 0x728591839362927175219286728386328132 2 3 (64011442426672) box12112_17_gram242 box12112_17_gram243
private theorem box12112_17_gram241_checked : box12112_17_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram240_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram241_run box12112_17_gram241_left_eq box12112_17_gram241_right_eq box12112_17_gram242_checked box12112_17_gram243_checked

private theorem box12112_17_gram244_run : box12112_17_gram240_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram240_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram240_right

private def box12112_17_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram240_right 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram244_left : Option (Grid 12) := box12112_17_gram244_leftRows.map Grid.ofRows
private theorem box12112_17_gram244_left_eq : splitChild? row12112Orientation.signs box12112_17_gram240_right 0 0 2 3 (64011442426672) false = box12112_17_gram244_left := by decide +kernel

private def box12112_17_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram240_right 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram244_right : Option (Grid 12) := box12112_17_gram244_rightRows.map Grid.ofRows
private theorem box12112_17_gram244_right_eq : splitChild? row12112Orientation.signs box12112_17_gram240_right 0 0 2 3 (64011442426672) true = box12112_17_gram244_right := by decide +kernel

private def box12112_17_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram244_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130))).map Grid.toRows)
private def box12112_17_gram245_run0 : Option (Grid 12) := box12112_17_gram245_run0Rows.map Grid.ofRows
private theorem box12112_17_gram245_run0_eq : (box12112_17_gram244_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130)) = box12112_17_gram245_run0 := by decide +kernel

private theorem box12112_17_gram245_run : box12112_17_gram244_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130) = box12112_17_gram245_run0 :=
  box12112_17_gram245_run0_eq

private def box12112_17_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram245_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram245_left : Option (Grid 12) := box12112_17_gram245_leftRows.map Grid.ofRows
private theorem box12112_17_gram245_left_eq : splitChild? row12112Orientation.signs box12112_17_gram245_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram245_left := by decide +kernel

private def box12112_17_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram245_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram245_right : Option (Grid 12) := box12112_17_gram245_rightRows.map Grid.ofRows
private theorem box12112_17_gram245_right_eq : splitChild? row12112Orientation.signs box12112_17_gram245_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram245_right := by decide +kernel

private def box12112_17_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram245_left.bind (run row12112Orientation.signs 4 0x9062653261326032))).map Grid.toRows)
private def box12112_17_gram246_run0 : Option (Grid 12) := box12112_17_gram246_run0Rows.map Grid.ofRows
private theorem box12112_17_gram246_run0_eq : (box12112_17_gram245_left.bind (run row12112Orientation.signs 4 0x9062653261326032)) = box12112_17_gram246_run0 := by decide +kernel

private theorem box12112_17_gram246_run : box12112_17_gram245_left.bind (run row12112Orientation.signs 4 0x9062653261326032) = box12112_17_gram246_run0 :=
  box12112_17_gram246_run0_eq

private def box12112_17_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram246_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram246_left : Option (Grid 12) := box12112_17_gram246_leftRows.map Grid.ofRows
private theorem box12112_17_gram246_left_eq : splitChild? row12112Orientation.signs box12112_17_gram246_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram246_left := by decide +kernel

private def box12112_17_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram246_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram246_right : Option (Grid 12) := box12112_17_gram246_rightRows.map Grid.ofRows
private theorem box12112_17_gram246_right_eq : splitChild? row12112Orientation.signs box12112_17_gram246_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram246_right := by decide +kernel

private def box12112_17_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram246_left.bind (run row12112Orientation.signs 26 0x61988196918681638690908680638690906595829562927190717132728591837063936275219286768372835082805286328132))).map Grid.toRows)
private def box12112_17_gram247_run0 : Option (Grid 12) := box12112_17_gram247_run0Rows.map Grid.ofRows
private theorem box12112_17_gram247_run0_eq : (box12112_17_gram246_left.bind (run row12112Orientation.signs 26 0x61988196918681638690908680638690906595829562927190717132728591837063936275219286768372835082805286328132)) = box12112_17_gram247_run0 := by decide +kernel

private theorem box12112_17_gram247_run : box12112_17_gram246_left.bind (run row12112Orientation.signs 26 0x61988196918681638690908680638690906595829562927190717132728591837063936275219286768372835082805286328132) = box12112_17_gram247_run0 :=
  box12112_17_gram247_run0_eq

def box12112_17_gram247 : Tree 12 := .close 26 0x61988196918681638690908680638690906595829562927190717132728591837063936275219286768372835082805286328132
private theorem box12112_17_gram247_checked : box12112_17_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram247_run (by decide +kernel)

private def box12112_17_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram246_right.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2636582b3728690a194b2639182b3729052907195869286b276b16576839562805286326532713270325032927172837183538291825182508286528132))).map Grid.toRows)
private def box12112_17_gram248_run0 : Option (Grid 12) := box12112_17_gram248_run0Rows.map Grid.ofRows
private theorem box12112_17_gram248_run0_eq : (box12112_17_gram246_right.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b2636582b3728690a194b2639182b3729052907195869286b276b16576839562805286326532713270325032927172837183538291825182508286528132)) = box12112_17_gram248_run0 := by decide +kernel

private def box12112_17_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram248_run0.bind (run row12112Orientation.signs 2 0x21b7b1a5))).map Grid.toRows)
private def box12112_17_gram248_run32 : Option (Grid 12) := box12112_17_gram248_run32Rows.map Grid.ofRows
private theorem box12112_17_gram248_run32_eq : (box12112_17_gram248_run0.bind (run row12112Orientation.signs 2 0x21b7b1a5)) = box12112_17_gram248_run32 := by decide +kernel

private theorem box12112_17_gram248_run : box12112_17_gram246_right.bind (run row12112Orientation.signs 34 0x21b7b1a5b563b2636582b3728690a194b2639182b3729052907195869286b276b16576839562805286326532713270325032927172837183538291825182508286528132) = box12112_17_gram248_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x21b7b1a5b563b2636582b3728690a194b2639182b3729052907195869286b276b16576839562805286326532713270325032927172837183538291825182508286528132 box12112_17_gram248_run0_eq (box12112_17_gram248_run32_eq)

def box12112_17_gram248 : Tree 12 := .close 34 0x21b7b1a5b563b2636582b3728690a194b2639182b3729052907195869286b276b16576839562805286326532713270325032927172837183538291825182508286528132
private theorem box12112_17_gram248_checked : box12112_17_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram248_run (by decide +kernel)

def box12112_17_gram246 : Tree 12 := .split 4 0x9062653261326032 2 8 (-126464569001376) box12112_17_gram247 box12112_17_gram248
private theorem box12112_17_gram246_checked : box12112_17_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram246_run box12112_17_gram246_left_eq box12112_17_gram246_right_eq box12112_17_gram247_checked box12112_17_gram248_checked

private def box12112_17_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram245_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_17_gram249_run0 : Option (Grid 12) := box12112_17_gram249_run0Rows.map Grid.ofRows
private theorem box12112_17_gram249_run0_eq : (box12112_17_gram245_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_17_gram249_run0 := by decide +kernel

private theorem box12112_17_gram249_run : box12112_17_gram245_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_17_gram249_run0 :=
  box12112_17_gram249_run0_eq

private def box12112_17_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram249_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram249_left : Option (Grid 12) := box12112_17_gram249_leftRows.map Grid.ofRows
private theorem box12112_17_gram249_left_eq : splitChild? row12112Orientation.signs box12112_17_gram249_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram249_left := by decide +kernel

private def box12112_17_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram249_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram249_right : Option (Grid 12) := box12112_17_gram249_rightRows.map Grid.ofRows
private theorem box12112_17_gram249_right_eq : splitChild? row12112Orientation.signs box12112_17_gram249_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram249_right := by decide +kernel

private def box12112_17_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram249_left.bind (run row12112Orientation.signs 32 0x916464818690648061988196908691838163936284919271869092869065819391838063958265829562936271329271869092867285806390717521869071329071728575327132728570637521768372839183718350828152805286328132))).map Grid.toRows)
private def box12112_17_gram250_run0 : Option (Grid 12) := box12112_17_gram250_run0Rows.map Grid.ofRows
private theorem box12112_17_gram250_run0_eq : (box12112_17_gram249_left.bind (run row12112Orientation.signs 32 0x916464818690648061988196908691838163936284919271869092869065819391838063958265829562936271329271869092867285806390717521869071329071728575327132728570637521768372839183718350828152805286328132)) = box12112_17_gram250_run0 := by decide +kernel

private def box12112_17_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram250_run0.bind (run row12112Orientation.signs 16 0x9164648186906480619881969086918381639362849192718690928690658193))).map Grid.toRows)
private def box12112_17_gram250_run32 : Option (Grid 12) := box12112_17_gram250_run32Rows.map Grid.ofRows
private theorem box12112_17_gram250_run32_eq : (box12112_17_gram250_run0.bind (run row12112Orientation.signs 16 0x9164648186906480619881969086918381639362849192718690928690658193)) = box12112_17_gram250_run32 := by decide +kernel

private theorem box12112_17_gram250_run : box12112_17_gram249_left.bind (run row12112Orientation.signs 48 0x916464818690648061988196908691838163936284919271869092869065819391838063958265829562936271329271869092867285806390717521869071329071728575327132728570637521768372839183718350828152805286328132) = box12112_17_gram250_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x916464818690648061988196908691838163936284919271869092869065819391838063958265829562936271329271869092867285806390717521869071329071728575327132728570637521768372839183718350828152805286328132 box12112_17_gram250_run0_eq (box12112_17_gram250_run32_eq)

def box12112_17_gram250 : Tree 12 := .close 48 0x916464818690648061988196908691838163936284919271869092869065819391838063958265829562936271329271869092867285806390717521869071329071728575327132728570637521768372839183718350828152805286328132
private theorem box12112_17_gram250_checked : box12112_17_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram250_run (by decide +kernel)

private def box12112_17_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram249_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b17293626532713292719286b276b1657683728391835382518286328132))).map Grid.toRows)
private def box12112_17_gram251_run0 : Option (Grid 12) := box12112_17_gram251_run0Rows.map Grid.ofRows
private theorem box12112_17_gram251_run0_eq : (box12112_17_gram249_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b17293626532713292719286b276b1657683728391835382518286328132)) = box12112_17_gram251_run0 := by decide +kernel

private theorem box12112_17_gram251_run : box12112_17_gram249_right.bind (run row12112Orientation.signs 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b17293626532713292719286b276b1657683728391835382518286328132) = box12112_17_gram251_run0 :=
  box12112_17_gram251_run0_eq

def box12112_17_gram251 : Tree 12 := .close 32 0xb194b983b873b372b172b962713272b1b2719271b321b1a5a1949183b563b263b372b17293626532713292719286b276b1657683728391835382518286328132
private theorem box12112_17_gram251_checked : box12112_17_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram251_run (by decide +kernel)

def box12112_17_gram249 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-126464569001376) box12112_17_gram250 box12112_17_gram251
private theorem box12112_17_gram249_checked : box12112_17_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram249_run box12112_17_gram249_left_eq box12112_17_gram249_right_eq box12112_17_gram250_checked box12112_17_gram251_checked

def box12112_17_gram245 : Tree 12 := .split 7 0x8652815265325132503292712130 3 6 (-19427885268775) box12112_17_gram246 box12112_17_gram249
private theorem box12112_17_gram245_checked : box12112_17_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram245_run box12112_17_gram245_left_eq box12112_17_gram245_right_eq box12112_17_gram246_checked box12112_17_gram249_checked

private def box12112_17_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram244_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813292712130))).map Grid.toRows)
private def box12112_17_gram252_run0 : Option (Grid 12) := box12112_17_gram252_run0Rows.map Grid.ofRows
private theorem box12112_17_gram252_run0_eq : (box12112_17_gram244_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813292712130)) = box12112_17_gram252_run0 := by decide +kernel

private theorem box12112_17_gram252_run : box12112_17_gram244_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813292712130) = box12112_17_gram252_run0 :=
  box12112_17_gram252_run0_eq

private def box12112_17_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram252_run0 0 0 3 6 (-19427885268775) false).map Grid.toRows)
private def box12112_17_gram252_left : Option (Grid 12) := box12112_17_gram252_leftRows.map Grid.ofRows
private theorem box12112_17_gram252_left_eq : splitChild? row12112Orientation.signs box12112_17_gram252_run0 0 0 3 6 (-19427885268775) false = box12112_17_gram252_left := by decide +kernel

private def box12112_17_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram252_run0 0 0 3 6 (-19427885268775) true).map Grid.toRows)
private def box12112_17_gram252_right : Option (Grid 12) := box12112_17_gram252_rightRows.map Grid.ofRows
private theorem box12112_17_gram252_right_eq : splitChild? row12112Orientation.signs box12112_17_gram252_run0 0 0 3 6 (-19427885268775) true = box12112_17_gram252_right := by decide +kernel

private def box12112_17_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram252_left.bind (run row12112Orientation.signs 16 0x9276928592657683728395639582938286526598829692868673956286326532))).map Grid.toRows)
private def box12112_17_gram253_run0 : Option (Grid 12) := box12112_17_gram253_run0Rows.map Grid.ofRows
private theorem box12112_17_gram253_run0_eq : (box12112_17_gram252_left.bind (run row12112Orientation.signs 16 0x9276928592657683728395639582938286526598829692868673956286326532)) = box12112_17_gram253_run0 := by decide +kernel

private theorem box12112_17_gram253_run : box12112_17_gram252_left.bind (run row12112Orientation.signs 16 0x9276928592657683728395639582938286526598829692868673956286326532) = box12112_17_gram253_run0 :=
  box12112_17_gram253_run0_eq

def box12112_17_gram253 : Tree 12 := .close 16 0x9276928592657683728395639582938286526598829692868673956286326532
private theorem box12112_17_gram253_checked : box12112_17_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram253_run (by decide +kernel)

private def box12112_17_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram252_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032))).map Grid.toRows)
private def box12112_17_gram254_run0 : Option (Grid 12) := box12112_17_gram254_run0Rows.map Grid.ofRows
private theorem box12112_17_gram254_run0_eq : (box12112_17_gram252_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032)) = box12112_17_gram254_run0 := by decide +kernel

private theorem box12112_17_gram254_run : box12112_17_gram252_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032) = box12112_17_gram254_run0 :=
  box12112_17_gram254_run0_eq

def box12112_17_gram254 : Tree 12 := .close 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032
private theorem box12112_17_gram254_checked : box12112_17_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram254_run (by decide +kernel)

def box12112_17_gram252 : Tree 12 := .split 11 0x92717283918371837263936281528632813292712130 3 6 (-19427885268775) box12112_17_gram253 box12112_17_gram254
private theorem box12112_17_gram252_checked : box12112_17_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram252_run box12112_17_gram252_left_eq box12112_17_gram252_right_eq box12112_17_gram253_checked box12112_17_gram254_checked

def box12112_17_gram244 : Tree 12 := .split 0 0x0 2 3 (64011442426672) box12112_17_gram245 box12112_17_gram252
private theorem box12112_17_gram244_checked : box12112_17_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram244_run box12112_17_gram244_left_eq box12112_17_gram244_right_eq box12112_17_gram245_checked box12112_17_gram252_checked

def box12112_17_gram240 : Tree 12 := .split 8 0x513251208673b2637263506365326032 2 8 (-137985745758452) box12112_17_gram241 box12112_17_gram244
private theorem box12112_17_gram240_checked : box12112_17_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram240_run box12112_17_gram240_left_eq box12112_17_gram240_right_eq box12112_17_gram241_checked box12112_17_gram244_checked

private def box12112_17_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram239_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_17_gram255_run0 : Option (Grid 12) := box12112_17_gram255_run0Rows.map Grid.ofRows
private theorem box12112_17_gram255_run0_eq : (box12112_17_gram239_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_17_gram255_run0 := by decide +kernel

private theorem box12112_17_gram255_run : box12112_17_gram239_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_17_gram255_run0 :=
  box12112_17_gram255_run0_eq

private def box12112_17_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram255_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram255_left : Option (Grid 12) := box12112_17_gram255_leftRows.map Grid.ofRows
private theorem box12112_17_gram255_left_eq : splitChild? row12112Orientation.signs box12112_17_gram255_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram255_left := by decide +kernel

private def box12112_17_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram255_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram255_right : Option (Grid 12) := box12112_17_gram255_rightRows.map Grid.ofRows
private theorem box12112_17_gram255_right_eq : splitChild? row12112Orientation.signs box12112_17_gram255_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram255_right := by decide +kernel

private def box12112_17_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram255_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram256_run0 : Option (Grid 12) := box12112_17_gram256_run0Rows.map Grid.ofRows
private theorem box12112_17_gram256_run0_eq : (box12112_17_gram255_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram256_run0 := by decide +kernel

private theorem box12112_17_gram256_run : box12112_17_gram255_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram256_run0 :=
  box12112_17_gram256_run0_eq

private def box12112_17_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram256_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram256_left : Option (Grid 12) := box12112_17_gram256_leftRows.map Grid.ofRows
private theorem box12112_17_gram256_left_eq : splitChild? row12112Orientation.signs box12112_17_gram256_run0 0 0 2 3 (64011442426672) false = box12112_17_gram256_left := by decide +kernel

private def box12112_17_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram256_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram256_right : Option (Grid 12) := box12112_17_gram256_rightRows.map Grid.ofRows
private theorem box12112_17_gram256_right_eq : splitChild? row12112Orientation.signs box12112_17_gram256_run0 0 0 2 3 (64011442426672) true = box12112_17_gram256_right := by decide +kernel

private def box12112_17_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram256_left.bind (run row12112Orientation.signs 21 0x713292719071728570327521728575217283918371839362906281528052863281325132503292712130))).map Grid.toRows)
private def box12112_17_gram257_run0 : Option (Grid 12) := box12112_17_gram257_run0Rows.map Grid.ofRows
private theorem box12112_17_gram257_run0_eq : (box12112_17_gram256_left.bind (run row12112Orientation.signs 21 0x713292719071728570327521728575217283918371839362906281528052863281325132503292712130)) = box12112_17_gram257_run0 := by decide +kernel

private theorem box12112_17_gram257_run : box12112_17_gram256_left.bind (run row12112Orientation.signs 21 0x713292719071728570327521728575217283918371839362906281528052863281325132503292712130) = box12112_17_gram257_run0 :=
  box12112_17_gram257_run0_eq

private def box12112_17_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram257_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram257_left : Option (Grid 12) := box12112_17_gram257_leftRows.map Grid.ofRows
private theorem box12112_17_gram257_left_eq : splitChild? row12112Orientation.signs box12112_17_gram257_run0 0 0 3 6 (4418503317507) false = box12112_17_gram257_left := by decide +kernel

private def box12112_17_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram257_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram257_right : Option (Grid 12) := box12112_17_gram257_rightRows.map Grid.ofRows
private theorem box12112_17_gram257_right_eq : splitChild? row12112Orientation.signs box12112_17_gram257_run0 0 0 3 6 (4418503317507) true = box12112_17_gram257_right := by decide +kernel

private def box12112_17_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram257_left.bind (run row12112Orientation.signs 10 0x6198819691868163869086739062863261326032))).map Grid.toRows)
private def box12112_17_gram258_run0 : Option (Grid 12) := box12112_17_gram258_run0Rows.map Grid.ofRows
private theorem box12112_17_gram258_run0_eq : (box12112_17_gram257_left.bind (run row12112Orientation.signs 10 0x6198819691868163869086739062863261326032)) = box12112_17_gram258_run0 := by decide +kernel

private theorem box12112_17_gram258_run : box12112_17_gram257_left.bind (run row12112Orientation.signs 10 0x6198819691868163869086739062863261326032) = box12112_17_gram258_run0 :=
  box12112_17_gram258_run0_eq

def box12112_17_gram258 : Tree 12 := .close 10 0x6198819691868163869086739062863261326032
private theorem box12112_17_gram258_checked : box12112_17_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram258_run (by decide +kernel)

private def box12112_17_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram257_right.bind (run row12112Orientation.signs 28 0x8641869084906198819690868193918393628491907140318690928681637063439190718690768391838673706393629062763261326032))).map Grid.toRows)
private def box12112_17_gram259_run0 : Option (Grid 12) := box12112_17_gram259_run0Rows.map Grid.ofRows
private theorem box12112_17_gram259_run0_eq : (box12112_17_gram257_right.bind (run row12112Orientation.signs 28 0x8641869084906198819690868193918393628491907140318690928681637063439190718690768391838673706393629062763261326032)) = box12112_17_gram259_run0 := by decide +kernel

private theorem box12112_17_gram259_run : box12112_17_gram257_right.bind (run row12112Orientation.signs 28 0x8641869084906198819690868193918393628491907140318690928681637063439190718690768391838673706393629062763261326032) = box12112_17_gram259_run0 :=
  box12112_17_gram259_run0_eq

def box12112_17_gram259 : Tree 12 := .close 28 0x8641869084906198819690868193918393628491907140318690928681637063439190718690768391838673706393629062763261326032
private theorem box12112_17_gram259_checked : box12112_17_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram259_run (by decide +kernel)

def box12112_17_gram257 : Tree 12 := .split 21 0x713292719071728570327521728575217283918371839362906281528052863281325132503292712130 3 6 (4418503317507) box12112_17_gram258 box12112_17_gram259
private theorem box12112_17_gram257_checked : box12112_17_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram257_run box12112_17_gram257_left_eq box12112_17_gram257_right_eq box12112_17_gram258_checked box12112_17_gram259_checked

private def box12112_17_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram256_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_17_gram260_run0 : Option (Grid 12) := box12112_17_gram260_run0Rows.map Grid.ofRows
private theorem box12112_17_gram260_run0_eq : (box12112_17_gram256_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130)) = box12112_17_gram260_run0 := by decide +kernel

private theorem box12112_17_gram260_run : box12112_17_gram256_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130) = box12112_17_gram260_run0 :=
  box12112_17_gram260_run0_eq

def box12112_17_gram260 : Tree 12 := .close 10 0x8196918393628152863281326132513292712130
private theorem box12112_17_gram260_checked : box12112_17_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram260_run (by decide +kernel)

def box12112_17_gram256 : Tree 12 := .split 1 0x7283 2 3 (64011442426672) box12112_17_gram257 box12112_17_gram260
private theorem box12112_17_gram256_checked : box12112_17_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram256_run box12112_17_gram256_left_eq box12112_17_gram256_right_eq box12112_17_gram257_checked box12112_17_gram260_checked

private theorem box12112_17_gram261_run : box12112_17_gram255_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram255_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram255_right

private def box12112_17_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram255_right 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram261_left : Option (Grid 12) := box12112_17_gram261_leftRows.map Grid.ofRows
private theorem box12112_17_gram261_left_eq : splitChild? row12112Orientation.signs box12112_17_gram255_right 0 0 2 3 (64011442426672) false = box12112_17_gram261_left := by decide +kernel

private def box12112_17_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram255_right 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram261_right : Option (Grid 12) := box12112_17_gram261_rightRows.map Grid.ofRows
private theorem box12112_17_gram261_right_eq : splitChild? row12112Orientation.signs box12112_17_gram255_right 0 0 2 3 (64011442426672) true = box12112_17_gram261_right := by decide +kernel

private def box12112_17_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram261_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728586528152653251322130))).map Grid.toRows)
private def box12112_17_gram262_run0 : Option (Grid 12) := box12112_17_gram262_run0Rows.map Grid.ofRows
private theorem box12112_17_gram262_run0_eq : (box12112_17_gram261_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728586528152653251322130)) = box12112_17_gram262_run0 := by decide +kernel

private theorem box12112_17_gram262_run : box12112_17_gram261_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728586528152653251322130) = box12112_17_gram262_run0 :=
  box12112_17_gram262_run0_eq

private def box12112_17_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram262_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram262_left : Option (Grid 12) := box12112_17_gram262_leftRows.map Grid.ofRows
private theorem box12112_17_gram262_left_eq : splitChild? row12112Orientation.signs box12112_17_gram262_run0 0 0 3 6 (4418503317507) false = box12112_17_gram262_left := by decide +kernel

private def box12112_17_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram262_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram262_right : Option (Grid 12) := box12112_17_gram262_rightRows.map Grid.ofRows
private theorem box12112_17_gram262_right_eq : splitChild? row12112Orientation.signs box12112_17_gram262_run0 0 0 3 6 (4418503317507) true = box12112_17_gram262_right := by decide +kernel

private def box12112_17_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram262_left.bind (run row12112Orientation.signs 4 0x9362b16290626032))).map Grid.toRows)
private def box12112_17_gram263_run0 : Option (Grid 12) := box12112_17_gram263_run0Rows.map Grid.ofRows
private theorem box12112_17_gram263_run0_eq : (box12112_17_gram262_left.bind (run row12112Orientation.signs 4 0x9362b16290626032)) = box12112_17_gram263_run0 := by decide +kernel

private theorem box12112_17_gram263_run : box12112_17_gram262_left.bind (run row12112Orientation.signs 4 0x9362b16290626032) = box12112_17_gram263_run0 :=
  box12112_17_gram263_run0_eq

private def box12112_17_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram263_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram263_left : Option (Grid 12) := box12112_17_gram263_leftRows.map Grid.ofRows
private theorem box12112_17_gram263_left_eq : splitChild? row12112Orientation.signs box12112_17_gram263_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram263_left := by decide +kernel

private def box12112_17_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram263_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram263_right : Option (Grid 12) := box12112_17_gram263_rightRows.map Grid.ofRows
private theorem box12112_17_gram263_right_eq : splitChild? row12112Orientation.signs box12112_17_gram263_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram263_right := by decide +kernel

private def box12112_17_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram263_left.bind (run row12112Orientation.signs 5 0x70637683918386328132))).map Grid.toRows)
private def box12112_17_gram264_run0 : Option (Grid 12) := box12112_17_gram264_run0Rows.map Grid.ofRows
private theorem box12112_17_gram264_run0_eq : (box12112_17_gram263_left.bind (run row12112Orientation.signs 5 0x70637683918386328132)) = box12112_17_gram264_run0 := by decide +kernel

private theorem box12112_17_gram264_run : box12112_17_gram263_left.bind (run row12112Orientation.signs 5 0x70637683918386328132) = box12112_17_gram264_run0 :=
  box12112_17_gram264_run0_eq

private def box12112_17_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram264_run0 0 0 2 3 (57138531720175) false).map Grid.toRows)
private def box12112_17_gram264_left : Option (Grid 12) := box12112_17_gram264_leftRows.map Grid.ofRows
private theorem box12112_17_gram264_left_eq : splitChild? row12112Orientation.signs box12112_17_gram264_run0 0 0 2 3 (57138531720175) false = box12112_17_gram264_left := by decide +kernel

private def box12112_17_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram264_run0 0 0 2 3 (57138531720175) true).map Grid.toRows)
private def box12112_17_gram264_right : Option (Grid 12) := box12112_17_gram264_rightRows.map Grid.ofRows
private theorem box12112_17_gram264_right_eq : splitChild? row12112Orientation.signs box12112_17_gram264_run0 0 0 2 3 (57138531720175) true = box12112_17_gram264_right := by decide +kernel

private def box12112_17_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram264_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132b276a1947683728391835382936286322130))).map Grid.toRows)
private def box12112_17_gram265_run0 : Option (Grid 12) := box12112_17_gram265_run0Rows.map Grid.ofRows
private theorem box12112_17_gram265_run0_eq : (box12112_17_gram264_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132b276a1947683728391835382936286322130)) = box12112_17_gram265_run0 := by decide +kernel

private theorem box12112_17_gram265_run : box12112_17_gram264_left.bind (run row12112Orientation.signs 16 0xb1a5b563b372b172653271325132b276a1947683728391835382936286322130) = box12112_17_gram265_run0 :=
  box12112_17_gram265_run0_eq

def box12112_17_gram265 : Tree 12 := .close 16 0xb1a5b563b372b172653271325132b276a1947683728391835382936286322130
private theorem box12112_17_gram265_checked : box12112_17_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram264_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram265_run (by decide +kernel)

private def box12112_17_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram264_right.bind (run row12112Orientation.signs 17 0x61988196918381639362869092869062805286328132613260325032927190712130))).map Grid.toRows)
private def box12112_17_gram266_run0 : Option (Grid 12) := box12112_17_gram266_run0Rows.map Grid.ofRows
private theorem box12112_17_gram266_run0_eq : (box12112_17_gram264_right.bind (run row12112Orientation.signs 17 0x61988196918381639362869092869062805286328132613260325032927190712130)) = box12112_17_gram266_run0 := by decide +kernel

private theorem box12112_17_gram266_run : box12112_17_gram264_right.bind (run row12112Orientation.signs 17 0x61988196918381639362869092869062805286328132613260325032927190712130) = box12112_17_gram266_run0 :=
  box12112_17_gram266_run0_eq

def box12112_17_gram266 : Tree 12 := .close 17 0x61988196918381639362869092869062805286328132613260325032927190712130
private theorem box12112_17_gram266_checked : box12112_17_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram264_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram266_run (by decide +kernel)

def box12112_17_gram264 : Tree 12 := .split 5 0x70637683918386328132 2 3 (57138531720175) box12112_17_gram265 box12112_17_gram266
private theorem box12112_17_gram264_checked : box12112_17_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram264_run box12112_17_gram264_left_eq box12112_17_gram264_right_eq box12112_17_gram265_checked box12112_17_gram266_checked

private def box12112_17_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram263_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_17_gram267_run0 : Option (Grid 12) := box12112_17_gram267_run0Rows.map Grid.ofRows
private theorem box12112_17_gram267_run0_eq : (box12112_17_gram263_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132)) = box12112_17_gram267_run0 := by decide +kernel

private theorem box12112_17_gram267_run : box12112_17_gram263_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132) = box12112_17_gram267_run0 :=
  box12112_17_gram267_run0_eq

def box12112_17_gram267 : Tree 12 := .close 18 0x21b7b1a5b563b263b372b263b37265327132b276a1947683728353829182518286328132
private theorem box12112_17_gram267_checked : box12112_17_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram267_run (by decide +kernel)

def box12112_17_gram263 : Tree 12 := .split 4 0x9362b16290626032 2 8 (-126464569001376) box12112_17_gram264 box12112_17_gram267
private theorem box12112_17_gram263_checked : box12112_17_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram262_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram263_run box12112_17_gram263_left_eq box12112_17_gram263_right_eq box12112_17_gram264_checked box12112_17_gram267_checked

private def box12112_17_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram262_right.bind (run row12112Orientation.signs 3 0xb16286526532))).map Grid.toRows)
private def box12112_17_gram268_run0 : Option (Grid 12) := box12112_17_gram268_run0Rows.map Grid.ofRows
private theorem box12112_17_gram268_run0_eq : (box12112_17_gram262_right.bind (run row12112Orientation.signs 3 0xb16286526532)) = box12112_17_gram268_run0 := by decide +kernel

private theorem box12112_17_gram268_run : box12112_17_gram262_right.bind (run row12112Orientation.signs 3 0xb16286526532) = box12112_17_gram268_run0 :=
  box12112_17_gram268_run0_eq

private def box12112_17_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram268_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram268_left : Option (Grid 12) := box12112_17_gram268_leftRows.map Grid.ofRows
private theorem box12112_17_gram268_left_eq : splitChild? row12112Orientation.signs box12112_17_gram268_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram268_left := by decide +kernel

private def box12112_17_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram268_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram268_right : Option (Grid 12) := box12112_17_gram268_rightRows.map Grid.ofRows
private theorem box12112_17_gram268_right_eq : splitChild? row12112Orientation.signs box12112_17_gram268_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram268_right := by decide +kernel

private def box12112_17_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram268_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a1949183b563b263b372b1729362b263b37271327285b263b372b263b37292717521b263b372713272859183b263b372936275327285b26375327285752172838132))).map Grid.toRows)
private def box12112_17_gram269_run0 : Option (Grid 12) := box12112_17_gram269_run0Rows.map Grid.ofRows
private theorem box12112_17_gram269_run0_eq : (box12112_17_gram268_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a1949183b563b263b372b1729362b263b37271327285b263b372b263b37292717521b263b372713272859183b263b372936275327285b26375327285752172838132)) = box12112_17_gram269_run0 := by decide +kernel

private def box12112_17_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram269_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a194))).map Grid.toRows)
private def box12112_17_gram269_run32 : Option (Grid 12) := box12112_17_gram269_run32Rows.map Grid.ofRows
private theorem box12112_17_gram269_run32_eq : (box12112_17_gram269_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a194)) = box12112_17_gram269_run32 := by decide +kernel

private def box12112_17_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram269_run32.bind (run row12112Orientation.signs 2 0x51bab1a5))).map Grid.toRows)
private def box12112_17_gram269_run64 : Option (Grid 12) := box12112_17_gram269_run64Rows.map Grid.ofRows
private theorem box12112_17_gram269_run64_eq : (box12112_17_gram269_run32.bind (run row12112Orientation.signs 2 0x51bab1a5)) = box12112_17_gram269_run64 := by decide +kernel

private theorem box12112_17_gram269_run : box12112_17_gram268_left.bind (run row12112Orientation.signs 66 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a1949183b563b263b372b1729362b263b37271327285b263b372b263b37292717521b263b372713272859183b263b372936275327285b26375327285752172838132) = box12112_17_gram269_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a1949183b563b263b372b1729362b263b37271327285b263b372b263b37292717521b263b372713272859183b263b372936275327285b26375327285752172838132 box12112_17_gram269_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a194 box12112_17_gram269_run32_eq (box12112_17_gram269_run64_eq))

private def box12112_17_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram269_run64 0 0 2 3 (57138531720175) false).map Grid.toRows)
private def box12112_17_gram269_left : Option (Grid 12) := box12112_17_gram269_leftRows.map Grid.ofRows
private theorem box12112_17_gram269_left_eq : splitChild? row12112Orientation.signs box12112_17_gram269_run64 0 0 2 3 (57138531720175) false = box12112_17_gram269_left := by decide +kernel

private def box12112_17_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram269_run64 0 0 2 3 (57138531720175) true).map Grid.toRows)
private def box12112_17_gram269_right : Option (Grid 12) := box12112_17_gram269_rightRows.map Grid.ofRows
private theorem box12112_17_gram269_right_eq : splitChild? row12112Orientation.signs box12112_17_gram269_run64 0 0 2 3 (57138531720175) true = box12112_17_gram269_right := by decide +kernel

private def box12112_17_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram269_left.bind (run row12112Orientation.signs 3 0x538253212130))).map Grid.toRows)
private def box12112_17_gram270_run0 : Option (Grid 12) := box12112_17_gram270_run0Rows.map Grid.ofRows
private theorem box12112_17_gram270_run0_eq : (box12112_17_gram269_left.bind (run row12112Orientation.signs 3 0x538253212130)) = box12112_17_gram270_run0 := by decide +kernel

private theorem box12112_17_gram270_run : box12112_17_gram269_left.bind (run row12112Orientation.signs 3 0x538253212130) = box12112_17_gram270_run0 :=
  box12112_17_gram270_run0_eq

def box12112_17_gram270 : Tree 12 := .close 3 0x538253212130
private theorem box12112_17_gram270_checked : box12112_17_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram270_run (by decide +kernel)

private def box12112_17_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram269_right.bind (run row12112Orientation.signs 6 0xb1a2a1525132a2b1a2512130))).map Grid.toRows)
private def box12112_17_gram271_run0 : Option (Grid 12) := box12112_17_gram271_run0Rows.map Grid.ofRows
private theorem box12112_17_gram271_run0_eq : (box12112_17_gram269_right.bind (run row12112Orientation.signs 6 0xb1a2a1525132a2b1a2512130)) = box12112_17_gram271_run0 := by decide +kernel

private theorem box12112_17_gram271_run : box12112_17_gram269_right.bind (run row12112Orientation.signs 6 0xb1a2a1525132a2b1a2512130) = box12112_17_gram271_run0 :=
  box12112_17_gram271_run0_eq

def box12112_17_gram271 : Tree 12 := .close 6 0xb1a2a1525132a2b1a2512130
private theorem box12112_17_gram271_checked : box12112_17_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram269_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram271_run (by decide +kernel)

def box12112_17_gram269 : Tree 12 := .split 66 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a5a1949183b563b263b372b1729362b263b37271327285b263b372b263b37292717521b263b372713272859183b263b372936275327285b26375327285752172838132 2 3 (57138531720175) box12112_17_gram270 box12112_17_gram271
private theorem box12112_17_gram269_checked : box12112_17_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram269_run box12112_17_gram269_left_eq box12112_17_gram269_right_eq box12112_17_gram270_checked box12112_17_gram271_checked

private def box12112_17_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram268_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_17_gram272_run0 : Option (Grid 12) := box12112_17_gram272_run0Rows.map Grid.ofRows
private theorem box12112_17_gram272_run0_eq : (box12112_17_gram268_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132)) = box12112_17_gram272_run0 := by decide +kernel

private theorem box12112_17_gram272_run : box12112_17_gram268_right.bind (run row12112Orientation.signs 21 0x107371b2703272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132) = box12112_17_gram272_run0 :=
  box12112_17_gram272_run0_eq

def box12112_17_gram272 : Tree 12 := .close 21 0x107371b2703272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132
private theorem box12112_17_gram272_checked : box12112_17_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram268_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram272_run (by decide +kernel)

def box12112_17_gram268 : Tree 12 := .split 3 0xb16286526532 2 8 (-126464569001376) box12112_17_gram269 box12112_17_gram272
private theorem box12112_17_gram268_checked : box12112_17_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram262_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram268_run box12112_17_gram268_left_eq box12112_17_gram268_right_eq box12112_17_gram269_checked box12112_17_gram272_checked

def box12112_17_gram262 : Tree 12 := .split 11 0x72857521728592717521728586528152653251322130 3 6 (4418503317507) box12112_17_gram263 box12112_17_gram268
private theorem box12112_17_gram262_checked : box12112_17_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram261_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram262_run box12112_17_gram262_left_eq box12112_17_gram262_right_eq box12112_17_gram263_checked box12112_17_gram268_checked

private def box12112_17_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram261_right.bind (run row12112Orientation.signs 9 0x728592717521728386328132513250322130))).map Grid.toRows)
private def box12112_17_gram273_run0 : Option (Grid 12) := box12112_17_gram273_run0Rows.map Grid.ofRows
private theorem box12112_17_gram273_run0_eq : (box12112_17_gram261_right.bind (run row12112Orientation.signs 9 0x728592717521728386328132513250322130)) = box12112_17_gram273_run0 := by decide +kernel

private theorem box12112_17_gram273_run : box12112_17_gram261_right.bind (run row12112Orientation.signs 9 0x728592717521728386328132513250322130) = box12112_17_gram273_run0 :=
  box12112_17_gram273_run0_eq

private def box12112_17_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram273_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram273_left : Option (Grid 12) := box12112_17_gram273_leftRows.map Grid.ofRows
private theorem box12112_17_gram273_left_eq : splitChild? row12112Orientation.signs box12112_17_gram273_run0 0 0 3 6 (4418503317507) false = box12112_17_gram273_left := by decide +kernel

private def box12112_17_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram273_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram273_right : Option (Grid 12) := box12112_17_gram273_rightRows.map Grid.ofRows
private theorem box12112_17_gram273_right_eq : splitChild? row12112Orientation.signs box12112_17_gram273_run0 0 0 3 6 (4418503317507) true = box12112_17_gram273_right := by decide +kernel

private def box12112_17_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram273_left.bind (run row12112Orientation.signs 32 0x842184904296819692869186908661948263869064809086816380639052849190718690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032))).map Grid.toRows)
private def box12112_17_gram274_run0 : Option (Grid 12) := box12112_17_gram274_run0Rows.map Grid.ofRows
private theorem box12112_17_gram274_run0_eq : (box12112_17_gram273_left.bind (run row12112Orientation.signs 32 0x842184904296819692869186908661948263869064809086816380639052849190718690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032)) = box12112_17_gram274_run0 := by decide +kernel

private def box12112_17_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram274_run0.bind (run row12112Orientation.signs 13 0x8421849042968196928691869086619482638690648090868163))).map Grid.toRows)
private def box12112_17_gram274_run32 : Option (Grid 12) := box12112_17_gram274_run32Rows.map Grid.ofRows
private theorem box12112_17_gram274_run32_eq : (box12112_17_gram274_run0.bind (run row12112Orientation.signs 13 0x8421849042968196928691869086619482638690648090868163)) = box12112_17_gram274_run32 := by decide +kernel

private theorem box12112_17_gram274_run : box12112_17_gram273_left.bind (run row12112Orientation.signs 45 0x842184904296819692869186908661948263869064809086816380639052849190718690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032) = box12112_17_gram274_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x842184904296819692869186908661948263869064809086816380639052849190718690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032 box12112_17_gram274_run0_eq (box12112_17_gram274_run32_eq)

def box12112_17_gram274 : Tree 12 := .close 45 0x842184904296819692869186908661948263869064809086816380639052849190718690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032
private theorem box12112_17_gram274_checked : box12112_17_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram274_run (by decide +kernel)

private def box12112_17_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram273_right.bind (run row12112Orientation.signs 32 0x90719183718381638063936292718690b3879071b86071838163b063806370638690b38776839071b860a19491838673b06370639362b1629062763261326032))).map Grid.toRows)
private def box12112_17_gram275_run0 : Option (Grid 12) := box12112_17_gram275_run0Rows.map Grid.ofRows
private theorem box12112_17_gram275_run0_eq : (box12112_17_gram273_right.bind (run row12112Orientation.signs 32 0x90719183718381638063936292718690b3879071b86071838163b063806370638690b38776839071b860a19491838673b06370639362b1629062763261326032)) = box12112_17_gram275_run0 := by decide +kernel

private theorem box12112_17_gram275_run : box12112_17_gram273_right.bind (run row12112Orientation.signs 32 0x90719183718381638063936292718690b3879071b86071838163b063806370638690b38776839071b860a19491838673b06370639362b1629062763261326032) = box12112_17_gram275_run0 :=
  box12112_17_gram275_run0_eq

private def box12112_17_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram275_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram275_left : Option (Grid 12) := box12112_17_gram275_leftRows.map Grid.ofRows
private theorem box12112_17_gram275_left_eq : splitChild? row12112Orientation.signs box12112_17_gram275_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram275_left := by decide +kernel

private def box12112_17_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram275_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram275_right : Option (Grid 12) := box12112_17_gram275_rightRows.map Grid.ofRows
private theorem box12112_17_gram275_right_eq : splitChild? row12112Orientation.signs box12112_17_gram275_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram275_right := by decide +kernel

private def box12112_17_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram275_left.bind (run row12112Orientation.signs 7 0x8196918386929362928686328132))).map Grid.toRows)
private def box12112_17_gram276_run0 : Option (Grid 12) := box12112_17_gram276_run0Rows.map Grid.ofRows
private theorem box12112_17_gram276_run0_eq : (box12112_17_gram275_left.bind (run row12112Orientation.signs 7 0x8196918386929362928686328132)) = box12112_17_gram276_run0 := by decide +kernel

private theorem box12112_17_gram276_run : box12112_17_gram275_left.bind (run row12112Orientation.signs 7 0x8196918386929362928686328132) = box12112_17_gram276_run0 :=
  box12112_17_gram276_run0_eq

def box12112_17_gram276 : Tree 12 := .close 7 0x8196918386929362928686328132
private theorem box12112_17_gram276_checked : box12112_17_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram276_run (by decide +kernel)

private def box12112_17_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram275_right.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b3729071869076837183b263726381638063907186907683718381638063907186909183718381638063936292719071869091837183816380639362813292718690))).map Grid.toRows)
private def box12112_17_gram277_run0 : Option (Grid 12) := box12112_17_gram277_run0Rows.map Grid.ofRows
private theorem box12112_17_gram277_run0_eq : (box12112_17_gram275_right.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b3729071869076837183b263726381638063907186907683718381638063907186909183718381638063936292719071869091837183816380639362813292718690)) = box12112_17_gram277_run0 := by decide +kernel

private def box12112_17_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram277_run0.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b372))).map Grid.toRows)
private def box12112_17_gram277_run32 : Option (Grid 12) := box12112_17_gram277_run32Rows.map Grid.ofRows
private theorem box12112_17_gram277_run32_eq : (box12112_17_gram277_run0.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b372)) = box12112_17_gram277_run32 := by decide +kernel

private def box12112_17_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram277_run32.bind (run row12112Orientation.signs 8 0xb263b372b2637263b3727683b263b372))).map Grid.toRows)
private def box12112_17_gram277_run64 : Option (Grid 12) := box12112_17_gram277_run64Rows.map Grid.ofRows
private theorem box12112_17_gram277_run64_eq : (box12112_17_gram277_run32.bind (run row12112Orientation.signs 8 0xb263b372b2637263b3727683b263b372)) = box12112_17_gram277_run64 := by decide +kernel

private theorem box12112_17_gram277_run : box12112_17_gram275_right.bind (run row12112Orientation.signs 72 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b3729071869076837183b263726381638063907186907683718381638063907186909183718381638063936292719071869091837183816380639362813292718690) = box12112_17_gram277_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b3729071869076837183b263726381638063907186907683718381638063907186909183718381638063936292719071869091837183816380639362813292718690 box12112_17_gram277_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b372 box12112_17_gram277_run32_eq (box12112_17_gram277_run64_eq))

private def box12112_17_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram277_run64 0 0 2 3 (70884353133169) false).map Grid.toRows)
private def box12112_17_gram277_left : Option (Grid 12) := box12112_17_gram277_leftRows.map Grid.ofRows
private theorem box12112_17_gram277_left_eq : splitChild? row12112Orientation.signs box12112_17_gram277_run64 0 0 2 3 (70884353133169) false = box12112_17_gram277_left := by decide +kernel

private def box12112_17_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram277_run64 0 0 2 3 (70884353133169) true).map Grid.toRows)
private def box12112_17_gram277_right : Option (Grid 12) := box12112_17_gram277_rightRows.map Grid.ofRows
private theorem box12112_17_gram277_right_eq : splitChild? row12112Orientation.signs box12112_17_gram277_run64 0 0 2 3 (70884353133169) true = box12112_17_gram277_right := by decide +kernel

private def box12112_17_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram277_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130))).map Grid.toRows)
private def box12112_17_gram278_run0 : Option (Grid 12) := box12112_17_gram278_run0Rows.map Grid.ofRows
private theorem box12112_17_gram278_run0_eq : (box12112_17_gram277_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130)) = box12112_17_gram278_run0 := by decide +kernel

private theorem box12112_17_gram278_run : box12112_17_gram277_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130) = box12112_17_gram278_run0 :=
  box12112_17_gram278_run0_eq

def box12112_17_gram278 : Tree 12 := .close 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130
private theorem box12112_17_gram278_checked : box12112_17_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram277_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram278_run (by decide +kernel)

private def box12112_17_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram277_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918386328132713261322130))).map Grid.toRows)
private def box12112_17_gram279_run0 : Option (Grid 12) := box12112_17_gram279_run0Rows.map Grid.ofRows
private theorem box12112_17_gram279_run0_eq : (box12112_17_gram277_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918386328132713261322130)) = box12112_17_gram279_run0 := by decide +kernel

private theorem box12112_17_gram279_run : box12112_17_gram277_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918386328132713261322130) = box12112_17_gram279_run0 :=
  box12112_17_gram279_run0_eq

def box12112_17_gram279 : Tree 12 := .close 12 0x819681638692927192867283918386328132713261322130
private theorem box12112_17_gram279_checked : box12112_17_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram277_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram279_run (by decide +kernel)

def box12112_17_gram277 : Tree 12 := .split 72 0xb263b372b2637263b3727683b263b3728690b263b372b26372638063b3727683b2637263b37290718690768391837183b263726381638063b372936292719071869076837183b263726381638063b3729071869076837183b263726381638063907186907683718381638063907186909183718381638063936292719071869091837183816380639362813292718690 2 3 (70884353133169) box12112_17_gram278 box12112_17_gram279
private theorem box12112_17_gram277_checked : box12112_17_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram277_run box12112_17_gram277_left_eq box12112_17_gram277_right_eq box12112_17_gram278_checked box12112_17_gram279_checked

def box12112_17_gram275 : Tree 12 := .split 32 0x90719183718381638063936292718690b3879071b86071838163b063806370638690b38776839071b860a19491838673b06370639362b1629062763261326032 2 8 (-126464569001376) box12112_17_gram276 box12112_17_gram277
private theorem box12112_17_gram275_checked : box12112_17_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram275_run box12112_17_gram275_left_eq box12112_17_gram275_right_eq box12112_17_gram276_checked box12112_17_gram277_checked

def box12112_17_gram273 : Tree 12 := .split 9 0x728592717521728386328132513250322130 3 6 (4418503317507) box12112_17_gram274 box12112_17_gram275
private theorem box12112_17_gram273_checked : box12112_17_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram261_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram273_run box12112_17_gram273_left_eq box12112_17_gram273_right_eq box12112_17_gram274_checked box12112_17_gram275_checked

def box12112_17_gram261 : Tree 12 := .split 0 0x0 2 3 (64011442426672) box12112_17_gram262 box12112_17_gram273
private theorem box12112_17_gram261_checked : box12112_17_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram261_run box12112_17_gram261_left_eq box12112_17_gram261_right_eq box12112_17_gram262_checked box12112_17_gram273_checked

def box12112_17_gram255 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-137985745758452) box12112_17_gram256 box12112_17_gram261
private theorem box12112_17_gram255_checked : box12112_17_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram255_run box12112_17_gram255_left_eq box12112_17_gram255_right_eq box12112_17_gram256_checked box12112_17_gram261_checked

def box12112_17_gram239 : Tree 12 := .split 2 0x72832130 3 6 (-7504690975634) box12112_17_gram240 box12112_17_gram255
theorem box12112_17_gram239_checked : box12112_17_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram239_run box12112_17_gram239_left_eq box12112_17_gram239_right_eq box12112_17_gram240_checked box12112_17_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
