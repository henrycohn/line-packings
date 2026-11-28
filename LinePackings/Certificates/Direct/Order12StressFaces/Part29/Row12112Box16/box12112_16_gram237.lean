module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram179_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_16_gram237_run0 : Option (Grid 12) := box12112_16_gram237_run0Rows.map Grid.ofRows
private theorem box12112_16_gram237_run0_eq : (box12112_16_gram179_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_16_gram237_run0 := by decide +kernel

private theorem box12112_16_gram237_run : box12112_16_gram179_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_16_gram237_run0 :=
  box12112_16_gram237_run0_eq

private def box12112_16_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram237_run0 0 0 3 6 (-7946248382199) false).map Grid.toRows)
private def box12112_16_gram237_left : Option (Grid 12) := box12112_16_gram237_leftRows.map Grid.ofRows
private theorem box12112_16_gram237_left_eq : splitChild? row12112Orientation.signs box12112_16_gram237_run0 0 0 3 6 (-7946248382199) false = box12112_16_gram237_left := by decide +kernel

private def box12112_16_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram237_run0 0 0 3 6 (-7946248382199) true).map Grid.toRows)
private def box12112_16_gram237_right : Option (Grid 12) := box12112_16_gram237_rightRows.map Grid.ofRows
private theorem box12112_16_gram237_right_eq : splitChild? row12112Orientation.signs box12112_16_gram237_run0 0 0 3 6 (-7946248382199) true = box12112_16_gram237_right := by decide +kernel

private def box12112_16_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram237_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032))).map Grid.toRows)
private def box12112_16_gram238_run0 : Option (Grid 12) := box12112_16_gram238_run0Rows.map Grid.ofRows
private theorem box12112_16_gram238_run0_eq : (box12112_16_gram237_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032)) = box12112_16_gram238_run0 := by decide +kernel

private theorem box12112_16_gram238_run : box12112_16_gram237_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032) = box12112_16_gram238_run0 :=
  box12112_16_gram238_run0_eq

private def box12112_16_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram238_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram238_left : Option (Grid 12) := box12112_16_gram238_leftRows.map Grid.ofRows
private theorem box12112_16_gram238_left_eq : splitChild? row12112Orientation.signs box12112_16_gram238_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram238_left := by decide +kernel

private def box12112_16_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram238_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram238_right : Option (Grid 12) := box12112_16_gram238_rightRows.map Grid.ofRows
private theorem box12112_16_gram238_right_eq : splitChild? row12112Orientation.signs box12112_16_gram238_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram238_right := by decide +kernel

private def box12112_16_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram238_left.bind (run row12112Orientation.signs 9 0x728575217285918393629271752172838132))).map Grid.toRows)
private def box12112_16_gram239_run0 : Option (Grid 12) := box12112_16_gram239_run0Rows.map Grid.ofRows
private theorem box12112_16_gram239_run0_eq : (box12112_16_gram238_left.bind (run row12112Orientation.signs 9 0x728575217285918393629271752172838132)) = box12112_16_gram239_run0 := by decide +kernel

private theorem box12112_16_gram239_run : box12112_16_gram238_left.bind (run row12112Orientation.signs 9 0x728575217285918393629271752172838132) = box12112_16_gram239_run0 :=
  box12112_16_gram239_run0_eq

private def box12112_16_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram239_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram239_left : Option (Grid 12) := box12112_16_gram239_leftRows.map Grid.ofRows
private theorem box12112_16_gram239_left_eq : splitChild? row12112Orientation.signs box12112_16_gram239_run0 0 0 2 3 (63865195054313) false = box12112_16_gram239_left := by decide +kernel

private def box12112_16_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram239_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram239_right : Option (Grid 12) := box12112_16_gram239_rightRows.map Grid.ofRows
private theorem box12112_16_gram239_right_eq : splitChild? row12112Orientation.signs box12112_16_gram239_run0 0 0 2 3 (63865195054313) true = box12112_16_gram239_right := by decide +kernel

private def box12112_16_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram239_left.bind (run row12112Orientation.signs 19 0x8032829692868632927182969286728572839183718393628152863275328132513292712130))).map Grid.toRows)
private def box12112_16_gram240_run0 : Option (Grid 12) := box12112_16_gram240_run0Rows.map Grid.ofRows
private theorem box12112_16_gram240_run0_eq : (box12112_16_gram239_left.bind (run row12112Orientation.signs 19 0x8032829692868632927182969286728572839183718393628152863275328132513292712130)) = box12112_16_gram240_run0 := by decide +kernel

private theorem box12112_16_gram240_run : box12112_16_gram239_left.bind (run row12112Orientation.signs 19 0x8032829692868632927182969286728572839183718393628152863275328132513292712130) = box12112_16_gram240_run0 :=
  box12112_16_gram240_run0_eq

def box12112_16_gram240 : Tree 12 := .close 19 0x8032829692868632927182969286728572839183718393628152863275328132513292712130
private theorem box12112_16_gram240_checked : box12112_16_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram240_run (by decide +kernel)

private def box12112_16_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram239_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130))).map Grid.toRows)
private def box12112_16_gram241_run0 : Option (Grid 12) := box12112_16_gram241_run0Rows.map Grid.ofRows
private theorem box12112_16_gram241_run0_eq : (box12112_16_gram239_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130)) = box12112_16_gram241_run0 := by decide +kernel

private theorem box12112_16_gram241_run : box12112_16_gram239_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130) = box12112_16_gram241_run0 :=
  box12112_16_gram241_run0_eq

def box12112_16_gram241 : Tree 12 := .close 11 0x92769285768372839563938295628632653292712130
private theorem box12112_16_gram241_checked : box12112_16_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram241_run (by decide +kernel)

def box12112_16_gram239 : Tree 12 := .split 9 0x728575217285918393629271752172838132 2 3 (63865195054313) box12112_16_gram240 box12112_16_gram241
private theorem box12112_16_gram239_checked : box12112_16_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram239_run box12112_16_gram239_left_eq box12112_16_gram239_right_eq box12112_16_gram240_checked box12112_16_gram241_checked

private theorem box12112_16_gram242_run : box12112_16_gram238_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram238_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram238_right

private def box12112_16_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram238_right 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram242_left : Option (Grid 12) := box12112_16_gram242_leftRows.map Grid.ofRows
private theorem box12112_16_gram242_left_eq : splitChild? row12112Orientation.signs box12112_16_gram238_right 0 0 2 3 (63865195054313) false = box12112_16_gram242_left := by decide +kernel

private def box12112_16_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram238_right 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram242_right : Option (Grid 12) := box12112_16_gram242_rightRows.map Grid.ofRows
private theorem box12112_16_gram242_right_eq : splitChild? row12112Orientation.signs box12112_16_gram238_right 0 0 2 3 (63865195054313) true = box12112_16_gram242_right := by decide +kernel

private def box12112_16_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram242_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130))).map Grid.toRows)
private def box12112_16_gram243_run0 : Option (Grid 12) := box12112_16_gram243_run0Rows.map Grid.ofRows
private theorem box12112_16_gram243_run0_eq : (box12112_16_gram242_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130)) = box12112_16_gram243_run0 := by decide +kernel

private theorem box12112_16_gram243_run : box12112_16_gram242_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130) = box12112_16_gram243_run0 :=
  box12112_16_gram243_run0_eq

private def box12112_16_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram243_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram243_left : Option (Grid 12) := box12112_16_gram243_leftRows.map Grid.ofRows
private theorem box12112_16_gram243_left_eq : splitChild? row12112Orientation.signs box12112_16_gram243_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram243_left := by decide +kernel

private def box12112_16_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram243_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram243_right : Option (Grid 12) := box12112_16_gram243_rightRows.map Grid.ofRows
private theorem box12112_16_gram243_right_eq : splitChild? row12112Orientation.signs box12112_16_gram243_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram243_right := by decide +kernel

private def box12112_16_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram243_left.bind (run row12112Orientation.signs 4 0x9062653261326032))).map Grid.toRows)
private def box12112_16_gram244_run0 : Option (Grid 12) := box12112_16_gram244_run0Rows.map Grid.ofRows
private theorem box12112_16_gram244_run0_eq : (box12112_16_gram243_left.bind (run row12112Orientation.signs 4 0x9062653261326032)) = box12112_16_gram244_run0 := by decide +kernel

private theorem box12112_16_gram244_run : box12112_16_gram243_left.bind (run row12112Orientation.signs 4 0x9062653261326032) = box12112_16_gram244_run0 :=
  box12112_16_gram244_run0_eq

private def box12112_16_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram244_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram244_left : Option (Grid 12) := box12112_16_gram244_leftRows.map Grid.ofRows
private theorem box12112_16_gram244_left_eq : splitChild? row12112Orientation.signs box12112_16_gram244_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram244_left := by decide +kernel

private def box12112_16_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram244_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram244_right : Option (Grid 12) := box12112_16_gram244_rightRows.map Grid.ofRows
private theorem box12112_16_gram244_right_eq : splitChild? row12112Orientation.signs box12112_16_gram244_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram244_right := by decide +kernel

private def box12112_16_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram244_left.bind (run row12112Orientation.signs 29 0x61988196816391728690928690869065806365828690906595829562907171329271728591837063936275219286768372835082805286328132))).map Grid.toRows)
private def box12112_16_gram245_run0 : Option (Grid 12) := box12112_16_gram245_run0Rows.map Grid.ofRows
private theorem box12112_16_gram245_run0_eq : (box12112_16_gram244_left.bind (run row12112Orientation.signs 29 0x61988196816391728690928690869065806365828690906595829562907171329271728591837063936275219286768372835082805286328132)) = box12112_16_gram245_run0 := by decide +kernel

private theorem box12112_16_gram245_run : box12112_16_gram244_left.bind (run row12112Orientation.signs 29 0x61988196816391728690928690869065806365828690906595829562907171329271728591837063936275219286768372835082805286328132) = box12112_16_gram245_run0 :=
  box12112_16_gram245_run0_eq

def box12112_16_gram245 : Tree 12 := .close 29 0x61988196816391728690928690869065806365828690906595829562907171329271728591837063936275219286768372835082805286328132
private theorem box12112_16_gram245_checked : box12112_16_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram245_run (by decide +kernel)

private def box12112_16_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram244_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194b2639182b37271329286b276b165768372836582518286328132))).map Grid.toRows)
private def box12112_16_gram246_run0 : Option (Grid 12) := box12112_16_gram246_run0Rows.map Grid.ofRows
private theorem box12112_16_gram246_run0_eq : (box12112_16_gram244_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194b2639182b37271329286b276b165768372836582518286328132)) = box12112_16_gram246_run0 := by decide +kernel

private theorem box12112_16_gram246_run : box12112_16_gram244_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194b2639182b37271329286b276b165768372836582518286328132) = box12112_16_gram246_run0 :=
  box12112_16_gram246_run0_eq

def box12112_16_gram246 : Tree 12 := .close 19 0x21b7b1a5b563b263b372a194b2639182b37271329286b276b165768372836582518286328132
private theorem box12112_16_gram246_checked : box12112_16_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram246_run (by decide +kernel)

def box12112_16_gram244 : Tree 12 := .split 4 0x9062653261326032 2 8 (-126123127244602) box12112_16_gram245 box12112_16_gram246
private theorem box12112_16_gram244_checked : box12112_16_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram244_run box12112_16_gram244_left_eq box12112_16_gram244_right_eq box12112_16_gram245_checked box12112_16_gram246_checked

private def box12112_16_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram243_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_16_gram247_run0 : Option (Grid 12) := box12112_16_gram247_run0Rows.map Grid.ofRows
private theorem box12112_16_gram247_run0_eq : (box12112_16_gram243_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_16_gram247_run0 := by decide +kernel

private theorem box12112_16_gram247_run : box12112_16_gram243_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_16_gram247_run0 :=
  box12112_16_gram247_run0_eq

private def box12112_16_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram247_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram247_left : Option (Grid 12) := box12112_16_gram247_leftRows.map Grid.ofRows
private theorem box12112_16_gram247_left_eq : splitChild? row12112Orientation.signs box12112_16_gram247_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram247_left := by decide +kernel

private def box12112_16_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram247_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram247_right : Option (Grid 12) := box12112_16_gram247_rightRows.map Grid.ofRows
private theorem box12112_16_gram247_right_eq : splitChild? row12112Orientation.signs box12112_16_gram247_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram247_right := by decide +kernel

private def box12112_16_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram247_left.bind (run row12112Orientation.signs 32 0x842184904210429681969286619440318690648090868063849143919071869090658193918395829362927190719286869071329071728570637521768372839183805286328132))).map Grid.toRows)
private def box12112_16_gram248_run0 : Option (Grid 12) := box12112_16_gram248_run0Rows.map Grid.ofRows
private theorem box12112_16_gram248_run0_eq : (box12112_16_gram247_left.bind (run row12112Orientation.signs 32 0x842184904210429681969286619440318690648090868063849143919071869090658193918395829362927190719286869071329071728570637521768372839183805286328132)) = box12112_16_gram248_run0 := by decide +kernel

private def box12112_16_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram248_run0.bind (run row12112Orientation.signs 4 0x8421849042104296))).map Grid.toRows)
private def box12112_16_gram248_run32 : Option (Grid 12) := box12112_16_gram248_run32Rows.map Grid.ofRows
private theorem box12112_16_gram248_run32_eq : (box12112_16_gram248_run0.bind (run row12112Orientation.signs 4 0x8421849042104296)) = box12112_16_gram248_run32 := by decide +kernel

private theorem box12112_16_gram248_run : box12112_16_gram247_left.bind (run row12112Orientation.signs 36 0x842184904210429681969286619440318690648090868063849143919071869090658193918395829362927190719286869071329071728570637521768372839183805286328132) = box12112_16_gram248_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x842184904210429681969286619440318690648090868063849143919071869090658193918395829362927190719286869071329071728570637521768372839183805286328132 box12112_16_gram248_run0_eq (box12112_16_gram248_run32_eq)

def box12112_16_gram248 : Tree 12 := .close 36 0x842184904210429681969286619440318690648090868063849143919071869090658193918395829362927190719286869071329071728570637521768372839183805286328132
private theorem box12112_16_gram248_checked : box12112_16_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram248_run (by decide +kernel)

private def box12112_16_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram247_right.bind (run row12112Orientation.signs 24 0xb372b36272b1b271b1a5a1949183b563b263b372b17293626532713292719286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_16_gram249_run0 : Option (Grid 12) := box12112_16_gram249_run0Rows.map Grid.ofRows
private theorem box12112_16_gram249_run0_eq : (box12112_16_gram247_right.bind (run row12112Orientation.signs 24 0xb372b36272b1b271b1a5a1949183b563b263b372b17293626532713292719286b276b165768372835382518286328132)) = box12112_16_gram249_run0 := by decide +kernel

private theorem box12112_16_gram249_run : box12112_16_gram247_right.bind (run row12112Orientation.signs 24 0xb372b36272b1b271b1a5a1949183b563b263b372b17293626532713292719286b276b165768372835382518286328132) = box12112_16_gram249_run0 :=
  box12112_16_gram249_run0_eq

def box12112_16_gram249 : Tree 12 := .close 24 0xb372b36272b1b271b1a5a1949183b563b263b372b17293626532713292719286b276b165768372835382518286328132
private theorem box12112_16_gram249_checked : box12112_16_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram249_run (by decide +kernel)

def box12112_16_gram247 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-126123127244602) box12112_16_gram248 box12112_16_gram249
private theorem box12112_16_gram247_checked : box12112_16_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram247_run box12112_16_gram247_left_eq box12112_16_gram247_right_eq box12112_16_gram248_checked box12112_16_gram249_checked

def box12112_16_gram243 : Tree 12 := .split 7 0x8652815265325132503292712130 3 6 (-19883711533846) box12112_16_gram244 box12112_16_gram247
private theorem box12112_16_gram243_checked : box12112_16_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram243_run box12112_16_gram243_left_eq box12112_16_gram243_right_eq box12112_16_gram244_checked box12112_16_gram247_checked

private def box12112_16_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram242_right.bind (run row12112Orientation.signs 10 0x9271728371837263917281528632813251322130))).map Grid.toRows)
private def box12112_16_gram250_run0 : Option (Grid 12) := box12112_16_gram250_run0Rows.map Grid.ofRows
private theorem box12112_16_gram250_run0_eq : (box12112_16_gram242_right.bind (run row12112Orientation.signs 10 0x9271728371837263917281528632813251322130)) = box12112_16_gram250_run0 := by decide +kernel

private theorem box12112_16_gram250_run : box12112_16_gram242_right.bind (run row12112Orientation.signs 10 0x9271728371837263917281528632813251322130) = box12112_16_gram250_run0 :=
  box12112_16_gram250_run0_eq

private def box12112_16_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram250_run0 0 0 3 6 (-19883711533846) false).map Grid.toRows)
private def box12112_16_gram250_left : Option (Grid 12) := box12112_16_gram250_leftRows.map Grid.ofRows
private theorem box12112_16_gram250_left_eq : splitChild? row12112Orientation.signs box12112_16_gram250_run0 0 0 3 6 (-19883711533846) false = box12112_16_gram250_left := by decide +kernel

private def box12112_16_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram250_run0 0 0 3 6 (-19883711533846) true).map Grid.toRows)
private def box12112_16_gram250_right : Option (Grid 12) := box12112_16_gram250_rightRows.map Grid.ofRows
private theorem box12112_16_gram250_right_eq : splitChild? row12112Orientation.signs box12112_16_gram250_run0 0 0 3 6 (-19883711533846) true = box12112_16_gram250_right := by decide +kernel

private def box12112_16_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram250_left.bind (run row12112Orientation.signs 16 0x9286869592859582956286329271659882969286918386739562936286326532))).map Grid.toRows)
private def box12112_16_gram251_run0 : Option (Grid 12) := box12112_16_gram251_run0Rows.map Grid.ofRows
private theorem box12112_16_gram251_run0_eq : (box12112_16_gram250_left.bind (run row12112Orientation.signs 16 0x9286869592859582956286329271659882969286918386739562936286326532)) = box12112_16_gram251_run0 := by decide +kernel

private theorem box12112_16_gram251_run : box12112_16_gram250_left.bind (run row12112Orientation.signs 16 0x9286869592859582956286329271659882969286918386739562936286326532) = box12112_16_gram251_run0 :=
  box12112_16_gram251_run0_eq

def box12112_16_gram251 : Tree 12 := .close 16 0x9286869592859582956286329271659882969286918386739562936286326532
private theorem box12112_16_gram251_checked : box12112_16_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram251_run (by decide +kernel)

private def box12112_16_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram250_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032))).map Grid.toRows)
private def box12112_16_gram252_run0 : Option (Grid 12) := box12112_16_gram252_run0Rows.map Grid.ofRows
private theorem box12112_16_gram252_run0_eq : (box12112_16_gram250_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032)) = box12112_16_gram252_run0 := by decide +kernel

private theorem box12112_16_gram252_run : box12112_16_gram250_right.bind (run row12112Orientation.signs 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032) = box12112_16_gram252_run0 :=
  box12112_16_gram252_run0_eq

def box12112_16_gram252 : Tree 12 := .close 20 0x61988196918393628690619892868163806386908673769090717063903176839183936261326032
private theorem box12112_16_gram252_checked : box12112_16_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram252_run (by decide +kernel)

def box12112_16_gram250 : Tree 12 := .split 10 0x9271728371837263917281528632813251322130 3 6 (-19883711533846) box12112_16_gram251 box12112_16_gram252
private theorem box12112_16_gram250_checked : box12112_16_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram250_run box12112_16_gram250_left_eq box12112_16_gram250_right_eq box12112_16_gram251_checked box12112_16_gram252_checked

def box12112_16_gram242 : Tree 12 := .split 0 0x0 2 3 (63865195054313) box12112_16_gram243 box12112_16_gram250
private theorem box12112_16_gram242_checked : box12112_16_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram242_run box12112_16_gram242_left_eq box12112_16_gram242_right_eq box12112_16_gram243_checked box12112_16_gram250_checked

def box12112_16_gram238 : Tree 12 := .split 7 0x5132512086737263506365326032 2 8 (-137666693116436) box12112_16_gram239 box12112_16_gram242
private theorem box12112_16_gram238_checked : box12112_16_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram238_run box12112_16_gram238_left_eq box12112_16_gram238_right_eq box12112_16_gram239_checked box12112_16_gram242_checked

private def box12112_16_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram237_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032))).map Grid.toRows)
private def box12112_16_gram253_run0 : Option (Grid 12) := box12112_16_gram253_run0Rows.map Grid.ofRows
private theorem box12112_16_gram253_run0_eq : (box12112_16_gram237_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032)) = box12112_16_gram253_run0 := by decide +kernel

private theorem box12112_16_gram253_run : box12112_16_gram237_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032) = box12112_16_gram253_run0 :=
  box12112_16_gram253_run0_eq

private def box12112_16_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram253_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram253_left : Option (Grid 12) := box12112_16_gram253_leftRows.map Grid.ofRows
private theorem box12112_16_gram253_left_eq : splitChild? row12112Orientation.signs box12112_16_gram253_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram253_left := by decide +kernel

private def box12112_16_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram253_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram253_right : Option (Grid 12) := box12112_16_gram253_rightRows.map Grid.ofRows
private theorem box12112_16_gram253_right_eq : splitChild? row12112Orientation.signs box12112_16_gram253_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram253_right := by decide +kernel

private def box12112_16_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram253_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_16_gram254_run0 : Option (Grid 12) := box12112_16_gram254_run0Rows.map Grid.ofRows
private theorem box12112_16_gram254_run0_eq : (box12112_16_gram253_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_16_gram254_run0 := by decide +kernel

private theorem box12112_16_gram254_run : box12112_16_gram253_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_16_gram254_run0 :=
  box12112_16_gram254_run0_eq

private def box12112_16_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram254_run0 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram254_left : Option (Grid 12) := box12112_16_gram254_leftRows.map Grid.ofRows
private theorem box12112_16_gram254_left_eq : splitChild? row12112Orientation.signs box12112_16_gram254_run0 0 0 2 3 (63865195054313) false = box12112_16_gram254_left := by decide +kernel

private def box12112_16_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram254_run0 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram254_right : Option (Grid 12) := box12112_16_gram254_rightRows.map Grid.ofRows
private theorem box12112_16_gram254_right_eq : splitChild? row12112Orientation.signs box12112_16_gram254_run0 0 0 2 3 (63865195054313) true = box12112_16_gram254_right := by decide +kernel

private def box12112_16_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram254_left.bind (run row12112Orientation.signs 20 0x90717132703292717285752172857521728391839362906280528632813251326032503292712130))).map Grid.toRows)
private def box12112_16_gram255_run0 : Option (Grid 12) := box12112_16_gram255_run0Rows.map Grid.ofRows
private theorem box12112_16_gram255_run0_eq : (box12112_16_gram254_left.bind (run row12112Orientation.signs 20 0x90717132703292717285752172857521728391839362906280528632813251326032503292712130)) = box12112_16_gram255_run0 := by decide +kernel

private theorem box12112_16_gram255_run : box12112_16_gram254_left.bind (run row12112Orientation.signs 20 0x90717132703292717285752172857521728391839362906280528632813251326032503292712130) = box12112_16_gram255_run0 :=
  box12112_16_gram255_run0_eq

private def box12112_16_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram255_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram255_left : Option (Grid 12) := box12112_16_gram255_leftRows.map Grid.ofRows
private theorem box12112_16_gram255_left_eq : splitChild? row12112Orientation.signs box12112_16_gram255_run0 0 0 3 6 (3991214769448) false = box12112_16_gram255_left := by decide +kernel

private def box12112_16_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram255_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram255_right : Option (Grid 12) := box12112_16_gram255_rightRows.map Grid.ofRows
private theorem box12112_16_gram255_right_eq : splitChild? row12112Orientation.signs box12112_16_gram255_run0 0 0 3 6 (3991214769448) true = box12112_16_gram255_right := by decide +kernel

private def box12112_16_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram255_left.bind (run row12112Orientation.signs 10 0x6198819691868163869091839362863261326032))).map Grid.toRows)
private def box12112_16_gram256_run0 : Option (Grid 12) := box12112_16_gram256_run0Rows.map Grid.ofRows
private theorem box12112_16_gram256_run0_eq : (box12112_16_gram255_left.bind (run row12112Orientation.signs 10 0x6198819691868163869091839362863261326032)) = box12112_16_gram256_run0 := by decide +kernel

private theorem box12112_16_gram256_run : box12112_16_gram255_left.bind (run row12112Orientation.signs 10 0x6198819691868163869091839362863261326032) = box12112_16_gram256_run0 :=
  box12112_16_gram256_run0_eq

def box12112_16_gram256 : Tree 12 := .close 10 0x6198819691868163869091839362863261326032
private theorem box12112_16_gram256_checked : box12112_16_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram256_run (by decide +kernel)

private def box12112_16_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram255_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908681939183936284919071403186909286718381637063439190718690768391838673706393629062763261326032))).map Grid.toRows)
private def box12112_16_gram257_run0 : Option (Grid 12) := box12112_16_gram257_run0Rows.map Grid.ofRows
private theorem box12112_16_gram257_run0_eq : (box12112_16_gram255_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908681939183936284919071403186909286718381637063439190718690768391838673706393629062763261326032)) = box12112_16_gram257_run0 := by decide +kernel

private theorem box12112_16_gram257_run : box12112_16_gram255_right.bind (run row12112Orientation.signs 29 0x86418690849061988196908681939183936284919071403186909286718381637063439190718690768391838673706393629062763261326032) = box12112_16_gram257_run0 :=
  box12112_16_gram257_run0_eq

def box12112_16_gram257 : Tree 12 := .close 29 0x86418690849061988196908681939183936284919071403186909286718381637063439190718690768391838673706393629062763261326032
private theorem box12112_16_gram257_checked : box12112_16_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram257_run (by decide +kernel)

def box12112_16_gram255 : Tree 12 := .split 20 0x90717132703292717285752172857521728391839362906280528632813251326032503292712130 3 6 (3991214769448) box12112_16_gram256 box12112_16_gram257
private theorem box12112_16_gram255_checked : box12112_16_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram255_run box12112_16_gram255_left_eq box12112_16_gram255_right_eq box12112_16_gram256_checked box12112_16_gram257_checked

private def box12112_16_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram254_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130))).map Grid.toRows)
private def box12112_16_gram258_run0 : Option (Grid 12) := box12112_16_gram258_run0Rows.map Grid.ofRows
private theorem box12112_16_gram258_run0_eq : (box12112_16_gram254_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130)) = box12112_16_gram258_run0 := by decide +kernel

private theorem box12112_16_gram258_run : box12112_16_gram254_right.bind (run row12112Orientation.signs 10 0x8196918393628152863281326132513292712130) = box12112_16_gram258_run0 :=
  box12112_16_gram258_run0_eq

def box12112_16_gram258 : Tree 12 := .close 10 0x8196918393628152863281326132513292712130
private theorem box12112_16_gram258_checked : box12112_16_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram254_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram258_run (by decide +kernel)

def box12112_16_gram254 : Tree 12 := .split 1 0x7285 2 3 (63865195054313) box12112_16_gram255 box12112_16_gram258
private theorem box12112_16_gram254_checked : box12112_16_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram253_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram254_run box12112_16_gram254_left_eq box12112_16_gram254_right_eq box12112_16_gram255_checked box12112_16_gram258_checked

private theorem box12112_16_gram259_run : box12112_16_gram253_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram253_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram253_right

private def box12112_16_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram253_right 0 0 2 3 (63865195054313) false).map Grid.toRows)
private def box12112_16_gram259_left : Option (Grid 12) := box12112_16_gram259_leftRows.map Grid.ofRows
private theorem box12112_16_gram259_left_eq : splitChild? row12112Orientation.signs box12112_16_gram253_right 0 0 2 3 (63865195054313) false = box12112_16_gram259_left := by decide +kernel

private def box12112_16_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram253_right 0 0 2 3 (63865195054313) true).map Grid.toRows)
private def box12112_16_gram259_right : Option (Grid 12) := box12112_16_gram259_rightRows.map Grid.ofRows
private theorem box12112_16_gram259_right_eq : splitChild? row12112Orientation.signs box12112_16_gram253_right 0 0 2 3 (63865195054313) true = box12112_16_gram259_right := by decide +kernel

private def box12112_16_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram259_left.bind (run row12112Orientation.signs 15 0x728575219271728572839183936286528152653281325132503292712130))).map Grid.toRows)
private def box12112_16_gram260_run0 : Option (Grid 12) := box12112_16_gram260_run0Rows.map Grid.ofRows
private theorem box12112_16_gram260_run0_eq : (box12112_16_gram259_left.bind (run row12112Orientation.signs 15 0x728575219271728572839183936286528152653281325132503292712130)) = box12112_16_gram260_run0 := by decide +kernel

private theorem box12112_16_gram260_run : box12112_16_gram259_left.bind (run row12112Orientation.signs 15 0x728575219271728572839183936286528152653281325132503292712130) = box12112_16_gram260_run0 :=
  box12112_16_gram260_run0_eq

private def box12112_16_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram260_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram260_left : Option (Grid 12) := box12112_16_gram260_leftRows.map Grid.ofRows
private theorem box12112_16_gram260_left_eq : splitChild? row12112Orientation.signs box12112_16_gram260_run0 0 0 3 6 (3991214769448) false = box12112_16_gram260_left := by decide +kernel

private def box12112_16_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram260_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram260_right : Option (Grid 12) := box12112_16_gram260_rightRows.map Grid.ofRows
private theorem box12112_16_gram260_right_eq : splitChild? row12112Orientation.signs box12112_16_gram260_run0 0 0 3 6 (3991214769448) true = box12112_16_gram260_right := by decide +kernel

private def box12112_16_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram260_left.bind (run row12112Orientation.signs 7 0xb0639362b1629062653261326032))).map Grid.toRows)
private def box12112_16_gram261_run0 : Option (Grid 12) := box12112_16_gram261_run0Rows.map Grid.ofRows
private theorem box12112_16_gram261_run0_eq : (box12112_16_gram260_left.bind (run row12112Orientation.signs 7 0xb0639362b1629062653261326032)) = box12112_16_gram261_run0 := by decide +kernel

private theorem box12112_16_gram261_run : box12112_16_gram260_left.bind (run row12112Orientation.signs 7 0xb0639362b1629062653261326032) = box12112_16_gram261_run0 :=
  box12112_16_gram261_run0_eq

private def box12112_16_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram261_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram261_left : Option (Grid 12) := box12112_16_gram261_leftRows.map Grid.ofRows
private theorem box12112_16_gram261_left_eq : splitChild? row12112Orientation.signs box12112_16_gram261_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram261_left := by decide +kernel

private def box12112_16_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram261_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram261_right : Option (Grid 12) := box12112_16_gram261_rightRows.map Grid.ofRows
private theorem box12112_16_gram261_right_eq : splitChild? row12112Orientation.signs box12112_16_gram261_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram261_right := by decide +kernel

private def box12112_16_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram261_left.bind (run row12112Orientation.signs 32 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b3219286b1a5b563b263b3728690b2638063b3728690b263b37292719071b263b3727132703272837285b2637532b38772857521b860a19472839183805286328132))).map Grid.toRows)
private def box12112_16_gram262_run0 : Option (Grid 12) := box12112_16_gram262_run0Rows.map Grid.ofRows
private theorem box12112_16_gram262_run0_eq : (box12112_16_gram261_left.bind (run row12112Orientation.signs 32 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b3219286b1a5b563b263b3728690b2638063b3728690b263b37292719071b263b3727132703272837285b2637532b38772857521b860a19472839183805286328132)) = box12112_16_gram262_run0 := by decide +kernel

private def box12112_16_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram262_run0.bind (run row12112Orientation.signs 16 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b321))).map Grid.toRows)
private def box12112_16_gram262_run32 : Option (Grid 12) := box12112_16_gram262_run32Rows.map Grid.ofRows
private theorem box12112_16_gram262_run32_eq : (box12112_16_gram262_run0.bind (run row12112Orientation.signs 16 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b321)) = box12112_16_gram262_run32 := by decide +kernel

private theorem box12112_16_gram262_run : box12112_16_gram261_left.bind (run row12112Orientation.signs 48 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b3219286b1a5b563b263b3728690b2638063b3728690b263b37292719071b263b3727132703272837285b2637532b38772857521b860a19472839183805286328132) = box12112_16_gram262_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b3219286b1a5b563b263b3728690b2638063b3728690b263b37292719071b263b3727132703272837285b2637532b38772857521b860a19472839183805286328132 box12112_16_gram262_run0_eq (box12112_16_gram262_run32_eq)

def box12112_16_gram262 : Tree 12 := .close 48 0x7196917676b37683b37272b1b321b1a5a1949183b563b263b372b1729362b3219286b1a5b563b263b3728690b2638063b3728690b263b37292719071b263b3727132703272837285b2637532b38772857521b860a19472839183805286328132
private theorem box12112_16_gram262_checked : box12112_16_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram262_run (by decide +kernel)

private def box12112_16_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram261_right.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_16_gram263_run0 : Option (Grid 12) := box12112_16_gram263_run0Rows.map Grid.ofRows
private theorem box12112_16_gram263_run0_eq : (box12112_16_gram261_right.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132)) = box12112_16_gram263_run0 := by decide +kernel

private theorem box12112_16_gram263_run : box12112_16_gram261_right.bind (run row12112Orientation.signs 20 0x217371b272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132) = box12112_16_gram263_run0 :=
  box12112_16_gram263_run0_eq

def box12112_16_gram263 : Tree 12 := .close 20 0x217371b272b1b271b1a5b563b263b372b17265327132b276a1947683728353829182518286328132
private theorem box12112_16_gram263_checked : box12112_16_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram263_run (by decide +kernel)

def box12112_16_gram261 : Tree 12 := .split 7 0xb0639362b1629062653261326032 2 8 (-126123127244602) box12112_16_gram262 box12112_16_gram263
private theorem box12112_16_gram261_checked : box12112_16_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram261_run box12112_16_gram261_left_eq box12112_16_gram261_right_eq box12112_16_gram262_checked box12112_16_gram263_checked

private def box12112_16_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram260_right.bind (run row12112Orientation.signs 5 0xb063b162865265326032))).map Grid.toRows)
private def box12112_16_gram264_run0 : Option (Grid 12) := box12112_16_gram264_run0Rows.map Grid.ofRows
private theorem box12112_16_gram264_run0_eq : (box12112_16_gram260_right.bind (run row12112Orientation.signs 5 0xb063b162865265326032)) = box12112_16_gram264_run0 := by decide +kernel

private theorem box12112_16_gram264_run : box12112_16_gram260_right.bind (run row12112Orientation.signs 5 0xb063b162865265326032) = box12112_16_gram264_run0 :=
  box12112_16_gram264_run0_eq

private def box12112_16_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram264_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram264_left : Option (Grid 12) := box12112_16_gram264_leftRows.map Grid.ofRows
private theorem box12112_16_gram264_left_eq : splitChild? row12112Orientation.signs box12112_16_gram264_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram264_left := by decide +kernel

private def box12112_16_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram264_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram264_right : Option (Grid 12) := box12112_16_gram264_rightRows.map Grid.ofRows
private theorem box12112_16_gram264_right_eq : splitChild? row12112Orientation.signs box12112_16_gram264_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram264_right := by decide +kernel

private def box12112_16_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram264_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b372b1729362a152a2b19271b321b1a5a1949183b563b263b372b172b263b3729362713292717283b263b37271327285b2637532b38772857521b86072839183805286328132))).map Grid.toRows)
private def box12112_16_gram265_run0 : Option (Grid 12) := box12112_16_gram265_run0Rows.map Grid.ofRows
private theorem box12112_16_gram265_run0_eq : (box12112_16_gram264_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b372b1729362a152a2b19271b321b1a5a1949183b563b263b372b172b263b3729362713292717283b263b37271327285b2637532b38772857521b86072839183805286328132)) = box12112_16_gram265_run0 := by decide +kernel

private def box12112_16_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram265_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563b372b1729362))).map Grid.toRows)
private def box12112_16_gram265_run32 : Option (Grid 12) := box12112_16_gram265_run32Rows.map Grid.ofRows
private theorem box12112_16_gram265_run32_eq : (box12112_16_gram265_run0.bind (run row12112Orientation.signs 8 0x51bab1a5a1949183b563b372b1729362)) = box12112_16_gram265_run32 := by decide +kernel

private theorem box12112_16_gram265_run : box12112_16_gram264_left.bind (run row12112Orientation.signs 40 0x51bab1a5a1949183b563b372b1729362a152a2b19271b321b1a5a1949183b563b263b372b172b263b3729362713292717283b263b37271327285b2637532b38772857521b86072839183805286328132) = box12112_16_gram265_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51bab1a5a1949183b563b372b1729362a152a2b19271b321b1a5a1949183b563b263b372b172b263b3729362713292717283b263b37271327285b2637532b38772857521b86072839183805286328132 box12112_16_gram265_run0_eq (box12112_16_gram265_run32_eq)

def box12112_16_gram265 : Tree 12 := .close 40 0x51bab1a5a1949183b563b372b1729362a152a2b19271b321b1a5a1949183b563b263b372b172b263b3729362713292717283b263b37271327285b2637532b38772857521b86072839183805286328132
private theorem box12112_16_gram265_checked : box12112_16_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram264_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram265_run (by decide +kernel)

private def box12112_16_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram264_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_16_gram266_run0 : Option (Grid 12) := box12112_16_gram266_run0Rows.map Grid.ofRows
private theorem box12112_16_gram266_run0_eq : (box12112_16_gram264_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132)) = box12112_16_gram266_run0 := by decide +kernel

private theorem box12112_16_gram266_run : box12112_16_gram264_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132) = box12112_16_gram266_run0 :=
  box12112_16_gram266_run0_eq

def box12112_16_gram266 : Tree 12 := .close 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132
private theorem box12112_16_gram266_checked : box12112_16_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram264_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram266_run (by decide +kernel)

def box12112_16_gram264 : Tree 12 := .split 5 0xb063b162865265326032 2 8 (-126123127244602) box12112_16_gram265 box12112_16_gram266
private theorem box12112_16_gram264_checked : box12112_16_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram260_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram264_run box12112_16_gram264_left_eq box12112_16_gram264_right_eq box12112_16_gram265_checked box12112_16_gram266_checked

def box12112_16_gram260 : Tree 12 := .split 15 0x728575219271728572839183936286528152653281325132503292712130 3 6 (3991214769448) box12112_16_gram261 box12112_16_gram264
private theorem box12112_16_gram260_checked : box12112_16_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram260_run box12112_16_gram260_left_eq box12112_16_gram260_right_eq box12112_16_gram261_checked box12112_16_gram264_checked

private def box12112_16_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram259_right.bind (run row12112Orientation.signs 10 0x9271728371837263815286328132513250322130))).map Grid.toRows)
private def box12112_16_gram267_run0 : Option (Grid 12) := box12112_16_gram267_run0Rows.map Grid.ofRows
private theorem box12112_16_gram267_run0_eq : (box12112_16_gram259_right.bind (run row12112Orientation.signs 10 0x9271728371837263815286328132513250322130)) = box12112_16_gram267_run0 := by decide +kernel

private theorem box12112_16_gram267_run : box12112_16_gram259_right.bind (run row12112Orientation.signs 10 0x9271728371837263815286328132513250322130) = box12112_16_gram267_run0 :=
  box12112_16_gram267_run0_eq

private def box12112_16_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram267_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram267_left : Option (Grid 12) := box12112_16_gram267_leftRows.map Grid.ofRows
private theorem box12112_16_gram267_left_eq : splitChild? row12112Orientation.signs box12112_16_gram267_run0 0 0 3 6 (3991214769448) false = box12112_16_gram267_left := by decide +kernel

private def box12112_16_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram267_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram267_right : Option (Grid 12) := box12112_16_gram267_rightRows.map Grid.ofRows
private theorem box12112_16_gram267_right_eq : splitChild? row12112Orientation.signs box12112_16_gram267_run0 0 0 3 6 (3991214769448) true = box12112_16_gram267_right := by decide +kernel

private def box12112_16_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram267_left.bind (run row12112Orientation.signs 32 0x61946481869064806198908681638063905284918690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032))).map Grid.toRows)
private def box12112_16_gram268_run0 : Option (Grid 12) := box12112_16_gram268_run0Rows.map Grid.ofRows
private theorem box12112_16_gram268_run0_eq : (box12112_16_gram267_left.bind (run row12112Orientation.signs 32 0x61946481869064806198908681638063905284918690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032)) = box12112_16_gram268_run0 := by decide +kernel

private def box12112_16_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram268_run0.bind (run row12112Orientation.signs 6 0x619464818690648061989086))).map Grid.toRows)
private def box12112_16_gram268_run32 : Option (Grid 12) := box12112_16_gram268_run32Rows.map Grid.ofRows
private theorem box12112_16_gram268_run32_eq : (box12112_16_gram268_run0.bind (run row12112Orientation.signs 6 0x619464818690648061989086)) = box12112_16_gram268_run32 := by decide +kernel

private theorem box12112_16_gram268_run : box12112_16_gram267_left.bind (run row12112Orientation.signs 38 0x61946481869064806198908681638063905284918690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032) = box12112_16_gram268_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946481869064806198908681638063905284918690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032 box12112_16_gram268_run0_eq (box12112_16_gram268_run32_eq)

def box12112_16_gram268 : Tree 12 := .close 38 0x61946481869064806198908681638063905284918690928691838163806395829562936290629271907186909286718381638063869090717063768391838673936290628632653261326032
private theorem box12112_16_gram268_checked : box12112_16_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram267_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram268_run (by decide +kernel)

private def box12112_16_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram267_right.bind (run row12112Orientation.signs 15 0x9071b3877683b860a19491838673b06370639362b1629062763261326032))).map Grid.toRows)
private def box12112_16_gram269_run0 : Option (Grid 12) := box12112_16_gram269_run0Rows.map Grid.ofRows
private theorem box12112_16_gram269_run0_eq : (box12112_16_gram267_right.bind (run row12112Orientation.signs 15 0x9071b3877683b860a19491838673b06370639362b1629062763261326032)) = box12112_16_gram269_run0 := by decide +kernel

private theorem box12112_16_gram269_run : box12112_16_gram267_right.bind (run row12112Orientation.signs 15 0x9071b3877683b860a19491838673b06370639362b1629062763261326032) = box12112_16_gram269_run0 :=
  box12112_16_gram269_run0_eq

private def box12112_16_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram269_run0 0 0 2 8 (-126123127244602) false).map Grid.toRows)
private def box12112_16_gram269_left : Option (Grid 12) := box12112_16_gram269_leftRows.map Grid.ofRows
private theorem box12112_16_gram269_left_eq : splitChild? row12112Orientation.signs box12112_16_gram269_run0 0 0 2 8 (-126123127244602) false = box12112_16_gram269_left := by decide +kernel

private def box12112_16_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram269_run0 0 0 2 8 (-126123127244602) true).map Grid.toRows)
private def box12112_16_gram269_right : Option (Grid 12) := box12112_16_gram269_rightRows.map Grid.ofRows
private theorem box12112_16_gram269_right_eq : splitChild? row12112Orientation.signs box12112_16_gram269_run0 0 0 2 8 (-126123127244602) true = box12112_16_gram269_right := by decide +kernel

private def box12112_16_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram269_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690))).map Grid.toRows)
private def box12112_16_gram270_run0 : Option (Grid 12) := box12112_16_gram270_run0Rows.map Grid.ofRows
private theorem box12112_16_gram270_run0_eq : (box12112_16_gram269_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690)) = box12112_16_gram270_run0 := by decide +kernel

private theorem box12112_16_gram270_run : box12112_16_gram269_left.bind (run row12112Orientation.signs 10 0x8196918386929362927192867283863281328690) = box12112_16_gram270_run0 :=
  box12112_16_gram270_run0_eq

def box12112_16_gram270 : Tree 12 := .close 10 0x8196918386929362927192867283863281328690
private theorem box12112_16_gram270_checked : box12112_16_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram269_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram270_run (by decide +kernel)

private def box12112_16_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram269_right.bind (run row12112Orientation.signs 32 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b2638063b3729362713292719071869072638063713290717683b2637263713286907683726380638690768380639071869091839071806370639362813292718690))).map Grid.toRows)
private def box12112_16_gram271_run0 : Option (Grid 12) := box12112_16_gram271_run0Rows.map Grid.ofRows
private theorem box12112_16_gram271_run0_eq : (box12112_16_gram269_right.bind (run row12112Orientation.signs 32 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b2638063b3729362713292719071869072638063713290717683b2637263713286907683726380638690768380639071869091839071806370639362813292718690)) = box12112_16_gram271_run0 := by decide +kernel

private def box12112_16_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram271_run0.bind (run row12112Orientation.signs 27 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b263))).map Grid.toRows)
private def box12112_16_gram271_run32 : Option (Grid 12) := box12112_16_gram271_run32Rows.map Grid.ofRows
private theorem box12112_16_gram271_run32_eq : (box12112_16_gram271_run0.bind (run row12112Orientation.signs 27 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b263)) = box12112_16_gram271_run32 := by decide +kernel

private theorem box12112_16_gram271_run : box12112_16_gram269_right.bind (run row12112Orientation.signs 59 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b2638063b3729362713292719071869072638063713290717683b2637263713286907683726380638690768380639071869091839071806370639362813292718690) = box12112_16_gram271_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b2638063b3729362713292719071869072638063713290717683b2637263713286907683726380638690768380639071869091839071806370639362813292718690 box12112_16_gram271_run0_eq (box12112_16_gram271_run32_eq)

private def box12112_16_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram271_run32 0 0 2 3 (70804221830350) false).map Grid.toRows)
private def box12112_16_gram271_left : Option (Grid 12) := box12112_16_gram271_leftRows.map Grid.ofRows
private theorem box12112_16_gram271_left_eq : splitChild? row12112Orientation.signs box12112_16_gram271_run32 0 0 2 3 (70804221830350) false = box12112_16_gram271_left := by decide +kernel

private def box12112_16_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram271_run32 0 0 2 3 (70804221830350) true).map Grid.toRows)
private def box12112_16_gram271_right : Option (Grid 12) := box12112_16_gram271_rightRows.map Grid.ofRows
private theorem box12112_16_gram271_right_eq : splitChild? row12112Orientation.signs box12112_16_gram271_run32 0 0 2 3 (70804221830350) true = box12112_16_gram271_right := by decide +kernel

private def box12112_16_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram271_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130))).map Grid.toRows)
private def box12112_16_gram272_run0 : Option (Grid 12) := box12112_16_gram272_run0Rows.map Grid.ofRows
private theorem box12112_16_gram272_run0_eq : (box12112_16_gram271_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130)) = box12112_16_gram272_run0 := by decide +kernel

private theorem box12112_16_gram272_run : box12112_16_gram271_left.bind (run row12112Orientation.signs 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130) = box12112_16_gram272_run0 :=
  box12112_16_gram272_run0_eq

def box12112_16_gram272 : Tree 12 := .close 15 0x21b7b1a572837183b563b263658253825182b37286326532813251322130
private theorem box12112_16_gram272_checked : box12112_16_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram271_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram272_run (by decide +kernel)

private def box12112_16_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram271_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918371838632813261322130))).map Grid.toRows)
private def box12112_16_gram273_run0 : Option (Grid 12) := box12112_16_gram273_run0Rows.map Grid.ofRows
private theorem box12112_16_gram273_run0_eq : (box12112_16_gram271_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918371838632813261322130)) = box12112_16_gram273_run0 := by decide +kernel

private theorem box12112_16_gram273_run : box12112_16_gram271_right.bind (run row12112Orientation.signs 12 0x819681638692927192867283918371838632813261322130) = box12112_16_gram273_run0 :=
  box12112_16_gram273_run0_eq

def box12112_16_gram273 : Tree 12 := .close 12 0x819681638692927192867283918371838632813261322130
private theorem box12112_16_gram273_checked : box12112_16_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram273_run (by decide +kernel)

def box12112_16_gram271 : Tree 12 := .split 59 0xb2637263b3727683b26372638163b37286907683b263b372b26372638063b37286907683b26372638063b3729071869076839183b2638063b3729362713292719071869072638063713290717683b2637263713286907683726380638690768380639071869091839071806370639362813292718690 2 3 (70804221830350) box12112_16_gram272 box12112_16_gram273
private theorem box12112_16_gram271_checked : box12112_16_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram271_run box12112_16_gram271_left_eq box12112_16_gram271_right_eq box12112_16_gram272_checked box12112_16_gram273_checked

def box12112_16_gram269 : Tree 12 := .split 15 0x9071b3877683b860a19491838673b06370639362b1629062763261326032 2 8 (-126123127244602) box12112_16_gram270 box12112_16_gram271
private theorem box12112_16_gram269_checked : box12112_16_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram269_run box12112_16_gram269_left_eq box12112_16_gram269_right_eq box12112_16_gram270_checked box12112_16_gram271_checked

def box12112_16_gram267 : Tree 12 := .split 10 0x9271728371837263815286328132513250322130 3 6 (3991214769448) box12112_16_gram268 box12112_16_gram269
private theorem box12112_16_gram267_checked : box12112_16_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram259_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram267_run box12112_16_gram267_left_eq box12112_16_gram267_right_eq box12112_16_gram268_checked box12112_16_gram269_checked

def box12112_16_gram259 : Tree 12 := .split 0 0x0 2 3 (63865195054313) box12112_16_gram260 box12112_16_gram267
private theorem box12112_16_gram259_checked : box12112_16_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram259_run box12112_16_gram259_left_eq box12112_16_gram259_right_eq box12112_16_gram260_checked box12112_16_gram267_checked

def box12112_16_gram253 : Tree 12 := .split 6 0x867350635162653261326032 2 8 (-137666693116436) box12112_16_gram254 box12112_16_gram259
private theorem box12112_16_gram253_checked : box12112_16_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram253_run box12112_16_gram253_left_eq box12112_16_gram253_right_eq box12112_16_gram254_checked box12112_16_gram259_checked

def box12112_16_gram237 : Tree 12 := .split 2 0x72832130 3 6 (-7946248382199) box12112_16_gram238 box12112_16_gram253
theorem box12112_16_gram237_checked : box12112_16_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram179_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram237_run box12112_16_gram237_left_eq box12112_16_gram237_right_eq box12112_16_gram238_checked box12112_16_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
