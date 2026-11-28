module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram168_left.bind (run row30493Orientation.signs 2 0x32652153))).map Grid.toRows)
private def box30493_10_gram169_run0 : Option (Grid 12) := box30493_10_gram169_run0Rows.map Grid.ofRows
private theorem box30493_10_gram169_run0_eq : (box30493_10_gram168_left.bind (run row30493Orientation.signs 2 0x32652153)) = box30493_10_gram169_run0 := by decide +kernel

private theorem box30493_10_gram169_run : box30493_10_gram168_left.bind (run row30493Orientation.signs 2 0x32652153) = box30493_10_gram169_run0 :=
  box30493_10_gram169_run0_eq

private def box30493_10_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram169_run0 0 0 3 5 (-93197953583197) false).map Grid.toRows)
private def box30493_10_gram169_left : Option (Grid 12) := box30493_10_gram169_leftRows.map Grid.ofRows
private theorem box30493_10_gram169_left_eq : splitChild? row30493Orientation.signs box30493_10_gram169_run0 0 0 3 5 (-93197953583197) false = box30493_10_gram169_left := by decide +kernel

private def box30493_10_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram169_run0 0 0 3 5 (-93197953583197) true).map Grid.toRows)
private def box30493_10_gram169_right : Option (Grid 12) := box30493_10_gram169_rightRows.map Grid.ofRows
private theorem box30493_10_gram169_right_eq : splitChild? row30493Orientation.signs box30493_10_gram169_run0 0 0 3 5 (-93197953583197) true = box30493_10_gram169_right := by decide +kernel

private def box30493_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram169_left.bind (run row30493Orientation.signs 32 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b0638753425343926072756270325032506197317631923140317450743071203120431032655493425343928762756263526152763291327032503243917631423140317120312032659165865371532153705363529532))).map Grid.toRows)
private def box30493_10_gram170_run0 : Option (Grid 12) := box30493_10_gram170_run0Rows.map Grid.ofRows
private theorem box30493_10_gram170_run0_eq : (box30493_10_gram169_left.bind (run row30493Orientation.signs 32 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b0638753425343926072756270325032506197317631923140317450743071203120431032655493425343928762756263526152763291327032503243917631423140317120312032659165865371532153705363529532)) = box30493_10_gram170_run0 := by decide +kernel

private def box30493_10_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram170_run0.bind (run row30493Orientation.signs 32 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b06387534253439260727562703250325061973176319231))).map Grid.toRows)
private def box30493_10_gram170_run32 : Option (Grid 12) := box30493_10_gram170_run32Rows.map Grid.ofRows
private theorem box30493_10_gram170_run32_eq : (box30493_10_gram170_run0.bind (run row30493Orientation.signs 32 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b06387534253439260727562703250325061973176319231)) = box30493_10_gram170_run32 := by decide +kernel

private def box30493_10_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram170_run32.bind (run row30493Orientation.signs 21 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061))).map Grid.toRows)
private def box30493_10_gram170_run64 : Option (Grid 12) := box30493_10_gram170_run64Rows.map Grid.ofRows
private theorem box30493_10_gram170_run64_eq : (box30493_10_gram170_run32.bind (run row30493Orientation.signs 21 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061)) = box30493_10_gram170_run64 := by decide +kernel

private theorem box30493_10_gram170_run : box30493_10_gram169_left.bind (run row30493Orientation.signs 85 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b0638753425343926072756270325032506197317631923140317450743071203120431032655493425343928762756263526152763291327032503243917631423140317120312032659165865371532153705363529532) = box30493_10_gram170_run64 :=
  run_from_eq row30493Orientation.signs 32 53 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b0638753425343926072756270325032506197317631923140317450743071203120431032655493425343928762756263526152763291327032503243917631423140317120312032659165865371532153705363529532 box30493_10_gram170_run0_eq (run_from_eq row30493Orientation.signs 32 21 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b06387534253439260727562703250325061973176319231 box30493_10_gram170_run32_eq (box30493_10_gram170_run64_eq))

def box30493_10_gram170 : Tree 12 := .close 85 0x81baa1b8b1a481738753756276b1b8a0b860b16081608650b475b075b1a4807387536072756276b1b061a04174b5b475b1a4a184b1608160865084ba5497b47580737492b8608650745087205497b0758073b0638753425343926072756270325032506197317631923140317450743071203120431032655493425343928762756263526152763291327032503243917631423140317120312032659165865371532153705363529532
private theorem box30493_10_gram170_checked : box30493_10_gram170.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram169_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram170_run (by decide +kernel)

private def box30493_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram169_right.bind (run row30493Orientation.signs 1 0x3265))).map Grid.toRows)
private def box30493_10_gram171_run0 : Option (Grid 12) := box30493_10_gram171_run0Rows.map Grid.ofRows
private theorem box30493_10_gram171_run0_eq : (box30493_10_gram169_right.bind (run row30493Orientation.signs 1 0x3265)) = box30493_10_gram171_run0 := by decide +kernel

private theorem box30493_10_gram171_run : box30493_10_gram169_right.bind (run row30493Orientation.signs 1 0x3265) = box30493_10_gram171_run0 :=
  box30493_10_gram171_run0_eq

private def box30493_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram171_run0 0 0 2 3 (118915656391710) false).map Grid.toRows)
private def box30493_10_gram171_left : Option (Grid 12) := box30493_10_gram171_leftRows.map Grid.ofRows
private theorem box30493_10_gram171_left_eq : splitChild? row30493Orientation.signs box30493_10_gram171_run0 0 0 2 3 (118915656391710) false = box30493_10_gram171_left := by decide +kernel

private def box30493_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram171_run0 0 0 2 3 (118915656391710) true).map Grid.toRows)
private def box30493_10_gram171_right : Option (Grid 12) := box30493_10_gram171_rightRows.map Grid.ofRows
private theorem box30493_10_gram171_right_eq : splitChild? row30493Orientation.signs box30493_10_gram171_run0 0 0 2 3 (118915656391710) true = box30493_10_gram171_right := by decide +kernel

private def box30493_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram171_left.bind (run row30493Orientation.signs 5 0x81607120865363527032))).map Grid.toRows)
private def box30493_10_gram172_run0 : Option (Grid 12) := box30493_10_gram172_run0Rows.map Grid.ofRows
private theorem box30493_10_gram172_run0_eq : (box30493_10_gram171_left.bind (run row30493Orientation.signs 5 0x81607120865363527032)) = box30493_10_gram172_run0 := by decide +kernel

private theorem box30493_10_gram172_run : box30493_10_gram171_left.bind (run row30493Orientation.signs 5 0x81607120865363527032) = box30493_10_gram172_run0 :=
  box30493_10_gram172_run0_eq

private def box30493_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram172_run0 0 0 3 5 (-81732581130039) false).map Grid.toRows)
private def box30493_10_gram172_left : Option (Grid 12) := box30493_10_gram172_leftRows.map Grid.ofRows
private theorem box30493_10_gram172_left_eq : splitChild? row30493Orientation.signs box30493_10_gram172_run0 0 0 3 5 (-81732581130039) false = box30493_10_gram172_left := by decide +kernel

private def box30493_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram172_run0 0 0 3 5 (-81732581130039) true).map Grid.toRows)
private def box30493_10_gram172_right : Option (Grid 12) := box30493_10_gram172_rightRows.map Grid.ofRows
private theorem box30493_10_gram172_right_eq : splitChild? row30493Orientation.signs box30493_10_gram172_run0 0 0 3 5 (-81732581130039) true = box30493_10_gram172_right := by decide +kernel

private def box30493_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram172_left.bind (run row30493Orientation.signs 19 0x9571641097839853875343926072876291329571763142314031312086537153215363529532))).map Grid.toRows)
private def box30493_10_gram173_run0 : Option (Grid 12) := box30493_10_gram173_run0Rows.map Grid.ofRows
private theorem box30493_10_gram173_run0_eq : (box30493_10_gram172_left.bind (run row30493Orientation.signs 19 0x9571641097839853875343926072876291329571763142314031312086537153215363529532)) = box30493_10_gram173_run0 := by decide +kernel

private theorem box30493_10_gram173_run : box30493_10_gram172_left.bind (run row30493Orientation.signs 19 0x9571641097839853875343926072876291329571763142314031312086537153215363529532) = box30493_10_gram173_run0 :=
  box30493_10_gram173_run0_eq

private def box30493_10_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram173_run0 0 0 2 3 (110814976158755) false).map Grid.toRows)
private def box30493_10_gram173_left : Option (Grid 12) := box30493_10_gram173_leftRows.map Grid.ofRows
private theorem box30493_10_gram173_left_eq : splitChild? row30493Orientation.signs box30493_10_gram173_run0 0 0 2 3 (110814976158755) false = box30493_10_gram173_left := by decide +kernel

private def box30493_10_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram173_run0 0 0 2 3 (110814976158755) true).map Grid.toRows)
private def box30493_10_gram173_right : Option (Grid 12) := box30493_10_gram173_rightRows.map Grid.ofRows
private theorem box30493_10_gram173_right_eq : splitChild? row30493Orientation.signs box30493_10_gram173_run0 0 0 2 3 (110814976158755) true = box30493_10_gram173_right := by decide +kernel

private def box30493_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram173_left.bind (run row30493Orientation.signs 20 0x74505431549674939783507387536072756276326410431060726352763270325032423140313120))).map Grid.toRows)
private def box30493_10_gram174_run0 : Option (Grid 12) := box30493_10_gram174_run0Rows.map Grid.ofRows
private theorem box30493_10_gram174_run0_eq : (box30493_10_gram173_left.bind (run row30493Orientation.signs 20 0x74505431549674939783507387536072756276326410431060726352763270325032423140313120)) = box30493_10_gram174_run0 := by decide +kernel

private theorem box30493_10_gram174_run : box30493_10_gram173_left.bind (run row30493Orientation.signs 20 0x74505431549674939783507387536072756276326410431060726352763270325032423140313120) = box30493_10_gram174_run0 :=
  box30493_10_gram174_run0_eq

private def box30493_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram174_run0 0 0 3 5 (-87465267356618) false).map Grid.toRows)
private def box30493_10_gram174_left : Option (Grid 12) := box30493_10_gram174_leftRows.map Grid.ofRows
private theorem box30493_10_gram174_left_eq : splitChild? row30493Orientation.signs box30493_10_gram174_run0 0 0 3 5 (-87465267356618) false = box30493_10_gram174_left := by decide +kernel

private def box30493_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram174_run0 0 0 3 5 (-87465267356618) true).map Grid.toRows)
private def box30493_10_gram174_right : Option (Grid 12) := box30493_10_gram174_rightRows.map Grid.ofRows
private theorem box30493_10_gram174_right_eq : splitChild? row30493Orientation.signs box30493_10_gram174_run0 0 0 3 5 (-87465267356618) true = box30493_10_gram174_right := by decide +kernel

private def box30493_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram174_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b075b061a041b860b5604085b075b1a4a184b560b16084bab475745381534392607275627632b860b560745031205497b07580735063875386534253615321534392635295325032))).map Grid.toRows)
private def box30493_10_gram175_run0 : Option (Grid 12) := box30493_10_gram175_run0Rows.map Grid.ofRows
private theorem box30493_10_gram175_run0_eq : (box30493_10_gram174_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8b075b061a041b860b5604085b075b1a4a184b560b16084bab475745381534392607275627632b860b560745031205497b07580735063875386534253615321534392635295325032)) = box30493_10_gram175_run0 := by decide +kernel

private def box30493_10_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram175_run0.bind (run row30493Orientation.signs 8 0x638586b0b8a0b0a8b075b061a041b860))).map Grid.toRows)
private def box30493_10_gram175_run32 : Option (Grid 12) := box30493_10_gram175_run32Rows.map Grid.ofRows
private theorem box30493_10_gram175_run32_eq : (box30493_10_gram175_run0.bind (run row30493Orientation.signs 8 0x638586b0b8a0b0a8b075b061a041b860)) = box30493_10_gram175_run32 := by decide +kernel

private theorem box30493_10_gram175_run : box30493_10_gram174_left.bind (run row30493Orientation.signs 40 0x638586b0b8a0b0a8b075b061a041b860b5604085b075b1a4a184b560b16084bab475745381534392607275627632b860b560745031205497b07580735063875386534253615321534392635295325032) = box30493_10_gram175_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x638586b0b8a0b0a8b075b061a041b860b5604085b075b1a4a184b560b16084bab475745381534392607275627632b860b560745031205497b07580735063875386534253615321534392635295325032 box30493_10_gram175_run0_eq (box30493_10_gram175_run32_eq)

def box30493_10_gram175 : Tree 12 := .close 40 0x638586b0b8a0b0a8b075b061a041b860b5604085b075b1a4a184b560b16084bab475745381534392607275627632b860b560745031205497b07580735063875386534253615321534392635295325032
private theorem box30493_10_gram175_checked : box30493_10_gram175.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram174_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram175_run (by decide +kernel)

private def box30493_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram174_right.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853745343925431b860b560745084ba5497b475b375437574534253439260727632a680b86074505497b07597838073875386534253815361534392635275325032))).map Grid.toRows)
private def box30493_10_gram176_run0 : Option (Grid 12) := box30493_10_gram176_run0Rows.map Grid.ofRows
private theorem box30493_10_gram176_run0_eq : (box30493_10_gram174_right.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853745343925431b860b560745084ba5497b475b375437574534253439260727632a680b86074505497b07597838073875386534253815361534392635275325032)) = box30493_10_gram176_run0 := by decide +kernel

private def box30493_10_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram176_run0.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853))).map Grid.toRows)
private def box30493_10_gram176_run32 : Option (Grid 12) := box30493_10_gram176_run32Rows.map Grid.ofRows
private theorem box30493_10_gram176_run32_eq : (box30493_10_gram176_run0.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853)) = box30493_10_gram176_run32 := by decide +kernel

private def box30493_10_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram176_run32.bind (run row30493Orientation.signs 3 0x638586b0b8a0))).map Grid.toRows)
private def box30493_10_gram176_run64 : Option (Grid 12) := box30493_10_gram176_run64Rows.map Grid.ofRows
private theorem box30493_10_gram176_run64_eq : (box30493_10_gram176_run32.bind (run row30493Orientation.signs 3 0x638586b0b8a0)) = box30493_10_gram176_run64 := by decide +kernel

private theorem box30493_10_gram176_run : box30493_10_gram174_right.bind (run row30493Orientation.signs 67 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853745343925431b860b560745084ba5497b475b375437574534253439260727632a680b86074505497b07597838073875386534253815361534392635275325032) = box30493_10_gram176_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853745343925431b860b560745084ba5497b475b375437574534253439260727632a680b86074505497b07597838073875386534253815361534392635275325032 box30493_10_gram176_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853 box30493_10_gram176_run32_eq (box30493_10_gram176_run64_eq))

def box30493_10_gram176 : Tree 12 := .close 67 0x638586b0b8a0b0a8a086b075a061a6b0b860b560b075a063b061a041a6b0b560a3b8b375b075b1a4a1b3a083b853b061a041b860b560b160a3b8b475b375b075b1a4a184b853745343925431b860b560745084ba5497b475b375437574534253439260727632a680b86074505497b07597838073875386534253815361534392635275325032
private theorem box30493_10_gram176_checked : box30493_10_gram176.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram174_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram176_run (by decide +kernel)

def box30493_10_gram174 : Tree 12 := .split 20 0x74505431549674939783507387536072756276326410431060726352763270325032423140313120 3 5 (-87465267356618) box30493_10_gram175 box30493_10_gram176
private theorem box30493_10_gram174_checked : box30493_10_gram174.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram173_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram174_run box30493_10_gram174_left_eq box30493_10_gram174_right_eq box30493_10_gram175_checked box30493_10_gram176_checked

private def box30493_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram173_right.bind (run row30493Orientation.signs 32 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431423140317450743087207120312043104210b5965496b97597838073506387538653215343926072756263529832763295327032503276314231403121303120))).map Grid.toRows)
private def box30493_10_gram177_run0 : Option (Grid 12) := box30493_10_gram177_run0Rows.map Grid.ofRows
private theorem box30493_10_gram177_run0_eq : (box30493_10_gram173_right.bind (run row30493Orientation.signs 32 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431423140317450743087207120312043104210b5965496b97597838073506387538653215343926072756263529832763295327032503276314231403121303120)) = box30493_10_gram177_run0 := by decide +kernel

private def box30493_10_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram177_run0.bind (run row30493Orientation.signs 32 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431))).map Grid.toRows)
private def box30493_10_gram177_run32 : Option (Grid 12) := box30493_10_gram177_run32Rows.map Grid.ofRows
private theorem box30493_10_gram177_run32_eq : (box30493_10_gram177_run0.bind (run row30493Orientation.signs 32 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431)) = box30493_10_gram177_run32 := by decide +kernel

private def box30493_10_gram177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram177_run32.bind (run row30493Orientation.signs 25 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153))).map Grid.toRows)
private def box30493_10_gram177_run64 : Option (Grid 12) := box30493_10_gram177_run64Rows.map Grid.ofRows
private theorem box30493_10_gram177_run64_eq : (box30493_10_gram177_run32.bind (run row30493Orientation.signs 25 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153)) = box30493_10_gram177_run64 := by decide +kernel

private theorem box30493_10_gram177_run : box30493_10_gram173_right.bind (run row30493Orientation.signs 89 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431423140317450743087207120312043104210b5965496b97597838073506387538653215343926072756263529832763295327032503276314231403121303120) = box30493_10_gram177_run64 :=
  run_from_eq row30493Orientation.signs 32 57 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431423140317450743087207120312043104210b5965496b97597838073506387538653215343926072756263529832763295327032503276314231403121303120 box30493_10_gram177_run0_eq (run_from_eq row30493Orientation.signs 32 25 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431 box30493_10_gram177_run32_eq (box30493_10_gram177_run64_eq))

def box30493_10_gram177 : Tree 12 := .close 89 0xb3a5a385b375a5b3a583756276b1a3b1b371b361763161b0b160a3b8b59671b5b975b375b075b1a4b054a1b397838753b153756295715471a3414031b8608650b4507450763087205497b59674b5b975b475b375b075a1849783807350638753815384924392607275627632957154717431423140317450743087207120312043104210b5965496b97597838073506387538653215343926072756263529832763295327032503276314231403121303120
private theorem box30493_10_gram177_checked : box30493_10_gram177.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram173_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram177_run (by decide +kernel)

def box30493_10_gram173 : Tree 12 := .split 19 0x9571641097839853875343926072876291329571763142314031312086537153215363529532 2 3 (110814976158755) box30493_10_gram174 box30493_10_gram177
private theorem box30493_10_gram173_checked : box30493_10_gram173.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram172_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram173_run box30493_10_gram173_left_eq box30493_10_gram173_right_eq box30493_10_gram174_checked box30493_10_gram177_checked

private def box30493_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram172_right.bind (run row30493Orientation.signs 1 0x4253))).map Grid.toRows)
private def box30493_10_gram178_run0 : Option (Grid 12) := box30493_10_gram178_run0Rows.map Grid.ofRows
private theorem box30493_10_gram178_run0_eq : (box30493_10_gram172_right.bind (run row30493Orientation.signs 1 0x4253)) = box30493_10_gram178_run0 := by decide +kernel

private theorem box30493_10_gram178_run : box30493_10_gram172_right.bind (run row30493Orientation.signs 1 0x4253) = box30493_10_gram178_run0 :=
  box30493_10_gram178_run0_eq

private def box30493_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram178_run0 0 0 2 3 (110814976158755) false).map Grid.toRows)
private def box30493_10_gram178_left : Option (Grid 12) := box30493_10_gram178_leftRows.map Grid.ofRows
private theorem box30493_10_gram178_left_eq : splitChild? row30493Orientation.signs box30493_10_gram178_run0 0 0 2 3 (110814976158755) false = box30493_10_gram178_left := by decide +kernel

private def box30493_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram178_run0 0 0 2 3 (110814976158755) true).map Grid.toRows)
private def box30493_10_gram178_right : Option (Grid 12) := box30493_10_gram178_rightRows.map Grid.ofRows
private theorem box30493_10_gram178_right_eq : splitChild? row30493Orientation.signs box30493_10_gram178_run0 0 0 2 3 (110814976158755) true = box30493_10_gram178_right := by decide +kernel

private def box30493_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram178_left.bind (run row30493Orientation.signs 32 0x4382548195713120421081738153215384924031872031204210215340313120807382532153872031208273807387532153876076303120b3758653715363526052753270325032))).map Grid.toRows)
private def box30493_10_gram179_run0 : Option (Grid 12) := box30493_10_gram179_run0Rows.map Grid.ofRows
private theorem box30493_10_gram179_run0_eq : (box30493_10_gram178_left.bind (run row30493Orientation.signs 32 0x4382548195713120421081738153215384924031872031204210215340313120807382532153872031208273807387532153876076303120b3758653715363526052753270325032)) = box30493_10_gram179_run0 := by decide +kernel

private def box30493_10_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram179_run0.bind (run row30493Orientation.signs 4 0x4382548195713120))).map Grid.toRows)
private def box30493_10_gram179_run32 : Option (Grid 12) := box30493_10_gram179_run32Rows.map Grid.ofRows
private theorem box30493_10_gram179_run32_eq : (box30493_10_gram179_run0.bind (run row30493Orientation.signs 4 0x4382548195713120)) = box30493_10_gram179_run32 := by decide +kernel

private theorem box30493_10_gram179_run : box30493_10_gram178_left.bind (run row30493Orientation.signs 36 0x4382548195713120421081738153215384924031872031204210215340313120807382532153872031208273807387532153876076303120b3758653715363526052753270325032) = box30493_10_gram179_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x4382548195713120421081738153215384924031872031204210215340313120807382532153872031208273807387532153876076303120b3758653715363526052753270325032 box30493_10_gram179_run0_eq (box30493_10_gram179_run32_eq)

private def box30493_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram179_run32 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram179_left : Option (Grid 12) := box30493_10_gram179_leftRows.map Grid.ofRows
private theorem box30493_10_gram179_left_eq : splitChild? row30493Orientation.signs box30493_10_gram179_run32 0 0 3 5 (-75999894903460) false = box30493_10_gram179_left := by decide +kernel

private def box30493_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram179_run32 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram179_right : Option (Grid 12) := box30493_10_gram179_rightRows.map Grid.ofRows
private theorem box30493_10_gram179_right_eq : splitChild? row30493Orientation.signs box30493_10_gram179_run32 0 0 3 5 (-75999894903460) true = box30493_10_gram179_right := by decide +kernel

private def box30493_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram179_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b4503120a3b8a1b3b163b853b153615321534392543142314031b8603120a3b85497b375b075a184749397838073b853985387538653215363526052953275325032))).map Grid.toRows)
private def box30493_10_gram180_run0 : Option (Grid 12) := box30493_10_gram180_run0Rows.map Grid.ofRows
private theorem box30493_10_gram180_run0_eq : (box30493_10_gram179_left.bind (run row30493Orientation.signs 32 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b4503120a3b8a1b3b163b853b153615321534392543142314031b8603120a3b85497b375b075a184749397838073b853985387538653215363526052953275325032)) = box30493_10_gram180_run0 := by decide +kernel

private def box30493_10_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram180_run0.bind (run row30493Orientation.signs 22 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b450))).map Grid.toRows)
private def box30493_10_gram180_run32 : Option (Grid 12) := box30493_10_gram180_run32Rows.map Grid.ofRows
private theorem box30493_10_gram180_run32_eq : (box30493_10_gram180_run0.bind (run row30493Orientation.signs 22 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b450)) = box30493_10_gram180_run32 := by decide +kernel

private theorem box30493_10_gram180_run : box30493_10_gram179_left.bind (run row30493Orientation.signs 54 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b4503120a3b8a1b3b163b853b153615321534392543142314031b8603120a3b85497b375b075a184749397838073b853985387538653215363526052953275325032) = box30493_10_gram180_run32 :=
  run_from_eq row30493Orientation.signs 32 22 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b4503120a3b8a1b3b163b853b153615321534392543142314031b8603120a3b85497b375b075a184749397838073b853985387538653215363526052953275325032 box30493_10_gram180_run0_eq (box30493_10_gram180_run32_eq)

def box30493_10_gram180 : Tree 12 := .close 54 0x638586b0b8a0b0a8a086b075a061a6b0b860b560a063b061a061a6b0b1a4a1b3a0836153a0414031a680b4503120a3b8a1b3b163b853b153615321534392543142314031b8603120a3b85497b375b075a184749397838073b853985387538653215363526052953275325032
private theorem box30493_10_gram180_checked : box30493_10_gram180.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram180_run (by decide +kernel)

private def box30493_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram179_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8b496b975b1a4a1b39783a083b8539853b15361532153b860b45031206410a3b8b375b075a184768380739563b853875386536153215363526052753250325431))).map Grid.toRows)
private def box30493_10_gram181_run0 : Option (Grid 12) := box30493_10_gram181_run0Rows.map Grid.ofRows
private theorem box30493_10_gram181_run0_eq : (box30493_10_gram179_right.bind (run row30493Orientation.signs 32 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8b496b975b1a4a1b39783a083b8539853b15361532153b860b45031206410a3b8b375b075a184768380739563b853875386536153215363526052753250325431)) = box30493_10_gram181_run0 := by decide +kernel

private def box30493_10_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram181_run0.bind (run row30493Orientation.signs 27 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8))).map Grid.toRows)
private def box30493_10_gram181_run32 : Option (Grid 12) := box30493_10_gram181_run32Rows.map Grid.ofRows
private theorem box30493_10_gram181_run32_eq : (box30493_10_gram181_run0.bind (run row30493Orientation.signs 27 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8)) = box30493_10_gram181_run32 := by decide +kernel

private theorem box30493_10_gram181_run : box30493_10_gram179_right.bind (run row30493Orientation.signs 59 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8b496b975b1a4a1b39783a083b8539853b15361532153b860b45031206410a3b8b375b075a184768380739563b853875386536153215363526052753250325431) = box30493_10_gram181_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8b496b975b1a4a1b39783a083b8539853b15361532153b860b45031206410a3b8b375b075a184768380739563b853875386536153215363526052753250325431 box30493_10_gram181_run0_eq (box30493_10_gram181_run32_eq)

def box30493_10_gram181 : Tree 12 := .close 59 0xb0a8b075a061a6b0b860b560a0b8a087a761b061a061a6b0b860a076b1a4a7b3a6b3a1b3a0836153b061a0414031a68071203120a3b8b496b975b1a4a1b39783a083b8539853b15361532153b860b45031206410a3b8b375b075a184768380739563b853875386536153215363526052753250325431
private theorem box30493_10_gram181_checked : box30493_10_gram181.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram179_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram181_run (by decide +kernel)

def box30493_10_gram179 : Tree 12 := .split 36 0x4382548195713120421081738153215384924031872031204210215340313120807382532153872031208273807387532153876076303120b3758653715363526052753270325032 3 5 (-75999894903460) box30493_10_gram180 box30493_10_gram181
private theorem box30493_10_gram179_checked : box30493_10_gram179.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram178_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram179_run box30493_10_gram179_left_eq box30493_10_gram179_right_eq box30493_10_gram180_checked box30493_10_gram181_checked

private def box30493_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram178_right.bind (run row30493Orientation.signs 32 0xb1a4b475a1848492749243925431438074507493807342534392543140318720431042105497b3757493978382738073985387534253815343926072876275627632503295714231403176507120312050732153635298329532753270322130))).map Grid.toRows)
private def box30493_10_gram182_run0 : Option (Grid 12) := box30493_10_gram182_run0Rows.map Grid.ofRows
private theorem box30493_10_gram182_run0_eq : (box30493_10_gram178_right.bind (run row30493Orientation.signs 32 0xb1a4b475a1848492749243925431438074507493807342534392543140318720431042105497b3757493978382738073985387534253815343926072876275627632503295714231403176507120312050732153635298329532753270322130)) = box30493_10_gram182_run0 := by decide +kernel

private def box30493_10_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram182_run0.bind (run row30493Orientation.signs 16 0xb1a4b475a1848492749243925431438074507493807342534392543140318720))).map Grid.toRows)
private def box30493_10_gram182_run32 : Option (Grid 12) := box30493_10_gram182_run32Rows.map Grid.ofRows
private theorem box30493_10_gram182_run32_eq : (box30493_10_gram182_run0.bind (run row30493Orientation.signs 16 0xb1a4b475a1848492749243925431438074507493807342534392543140318720)) = box30493_10_gram182_run32 := by decide +kernel

private theorem box30493_10_gram182_run : box30493_10_gram178_right.bind (run row30493Orientation.signs 48 0xb1a4b475a1848492749243925431438074507493807342534392543140318720431042105497b3757493978382738073985387534253815343926072876275627632503295714231403176507120312050732153635298329532753270322130) = box30493_10_gram182_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb1a4b475a1848492749243925431438074507493807342534392543140318720431042105497b3757493978382738073985387534253815343926072876275627632503295714231403176507120312050732153635298329532753270322130 box30493_10_gram182_run0_eq (box30493_10_gram182_run32_eq)

private def box30493_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram182_run32 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram182_left : Option (Grid 12) := box30493_10_gram182_leftRows.map Grid.ofRows
private theorem box30493_10_gram182_left_eq : splitChild? row30493Orientation.signs box30493_10_gram182_run32 0 0 3 5 (-75999894903460) false = box30493_10_gram182_left := by decide +kernel

private def box30493_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram182_run32 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram182_right : Option (Grid 12) := box30493_10_gram182_rightRows.map Grid.ofRows
private theorem box30493_10_gram182_right_eq : splitChild? row30493Orientation.signs box30493_10_gram182_run32 0 0 3 5 (-75999894903460) true = box30493_10_gram182_right := by decide +kernel

private def box30493_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram182_left.bind (run row30493Orientation.signs 32 0x81baa1b4b1a4a1848173b163b853b860872084bab475b37561536072756276325471b061b8608160745031205497b59674b5b975b075b1a4a1b39783b563b1639853875386537453715361532153635295325032a3415431))).map Grid.toRows)
private def box30493_10_gram183_run0 : Option (Grid 12) := box30493_10_gram183_run0Rows.map Grid.ofRows
private theorem box30493_10_gram183_run0_eq : (box30493_10_gram182_left.bind (run row30493Orientation.signs 32 0x81baa1b4b1a4a1848173b163b853b860872084bab475b37561536072756276325471b061b8608160745031205497b59674b5b975b075b1a4a1b39783b563b1639853875386537453715361532153635295325032a3415431)) = box30493_10_gram183_run0 := by decide +kernel

private def box30493_10_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram183_run0.bind (run row30493Orientation.signs 12 0x81baa1b4b1a4a1848173b163b853b860872084bab475b375))).map Grid.toRows)
private def box30493_10_gram183_run32 : Option (Grid 12) := box30493_10_gram183_run32Rows.map Grid.ofRows
private theorem box30493_10_gram183_run32_eq : (box30493_10_gram183_run0.bind (run row30493Orientation.signs 12 0x81baa1b4b1a4a1848173b163b853b860872084bab475b375)) = box30493_10_gram183_run32 := by decide +kernel

private theorem box30493_10_gram183_run : box30493_10_gram182_left.bind (run row30493Orientation.signs 44 0x81baa1b4b1a4a1848173b163b853b860872084bab475b37561536072756276325471b061b8608160745031205497b59674b5b975b075b1a4a1b39783b563b1639853875386537453715361532153635295325032a3415431) = box30493_10_gram183_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x81baa1b4b1a4a1848173b163b853b860872084bab475b37561536072756276325471b061b8608160745031205497b59674b5b975b075b1a4a1b39783b563b1639853875386537453715361532153635295325032a3415431 box30493_10_gram183_run0_eq (box30493_10_gram183_run32_eq)

def box30493_10_gram183 : Tree 12 := .close 44 0x81baa1b4b1a4a1848173b163b853b860872084bab475b37561536072756276325471b061b8608160745031205497b59674b5b975b075b1a4a1b39783b563b1639853875386537453715361532153635295325032a3415431
private theorem box30493_10_gram183_checked : box30493_10_gram183.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram182_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram183_run (by decide +kernel)

private def box30493_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram182_right.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4a1b38073b563b1636153215360725471b0617450872071203120a3b874b5b475b375b075b1a4a1b3b163b85386537653745361532153635275325032a3415431))).map Grid.toRows)
private def box30493_10_gram184_run0 : Option (Grid 12) := box30493_10_gram184_run0Rows.map Grid.ofRows
private theorem box30493_10_gram184_run0_eq : (box30493_10_gram182_right.bind (run row30493Orientation.signs 32 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4a1b38073b563b1636153215360725471b0617450872071203120a3b874b5b475b375b075b1a4a1b3b163b85386537653745361532153635275325032a3415431)) = box30493_10_gram184_run0 := by decide +kernel

private def box30493_10_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram184_run0.bind (run row30493Orientation.signs 23 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4))).map Grid.toRows)
private def box30493_10_gram184_run32 : Option (Grid 12) := box30493_10_gram184_run32Rows.map Grid.ofRows
private theorem box30493_10_gram184_run32_eq : (box30493_10_gram184_run0.bind (run row30493Orientation.signs 23 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4)) = box30493_10_gram184_run32 := by decide +kernel

private theorem box30493_10_gram184_run : box30493_10_gram182_right.bind (run row30493Orientation.signs 55 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4a1b38073b563b1636153215360725471b0617450872071203120a3b874b5b475b375b075b1a4a1b3b163b85386537653745361532153635275325032a3415431) = box30493_10_gram184_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4a1b38073b563b1636153215360725471b0617450872071203120a3b874b5b475b375b075b1a4a1b3b163b85386537653745361532153635275325032a3415431 box30493_10_gram184_run0_eq (box30493_10_gram184_run32_eq)

def box30493_10_gram184 : Tree 12 := .close 55 0x81baa1b771b6b1a461b3a783b163b85376538153715361536372756276b1a3b1b531b86071203120b475b375b1a4a1b38073b563b1636153215360725471b0617450872071203120a3b874b5b475b375b075b1a4a1b3b163b85386537653745361532153635275325032a3415431
private theorem box30493_10_gram184_checked : box30493_10_gram184.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram182_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram184_run (by decide +kernel)

def box30493_10_gram182 : Tree 12 := .split 48 0xb1a4b475a1848492749243925431438074507493807342534392543140318720431042105497b3757493978382738073985387534253815343926072876275627632503295714231403176507120312050732153635298329532753270322130 3 5 (-75999894903460) box30493_10_gram183 box30493_10_gram184
private theorem box30493_10_gram182_checked : box30493_10_gram182.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram178_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram182_run box30493_10_gram182_left_eq box30493_10_gram182_right_eq box30493_10_gram183_checked box30493_10_gram184_checked

def box30493_10_gram178 : Tree 12 := .split 1 0x4253 2 3 (110814976158755) box30493_10_gram179 box30493_10_gram182
private theorem box30493_10_gram178_checked : box30493_10_gram178.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram172_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram178_run box30493_10_gram178_left_eq box30493_10_gram178_right_eq box30493_10_gram179_checked box30493_10_gram182_checked

def box30493_10_gram172 : Tree 12 := .split 5 0x81607120865363527032 3 5 (-81732581130039) box30493_10_gram173 box30493_10_gram178
private theorem box30493_10_gram172_checked : box30493_10_gram172.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram172_run box30493_10_gram172_left_eq box30493_10_gram172_right_eq box30493_10_gram173_checked box30493_10_gram178_checked

private def box30493_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram171_right.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a1848193978380739853875342538492439260725072876275626152913295719731763192314231403174217120312042108653915361532153b072635298328632953270325032403121303120))).map Grid.toRows)
private def box30493_10_gram185_run0 : Option (Grid 12) := box30493_10_gram185_run0Rows.map Grid.ofRows
private theorem box30493_10_gram185_run0_eq : (box30493_10_gram171_right.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a1848193978380739853875342538492439260725072876275626152913295719731763192314231403174217120312042108653915361532153b072635298328632953270325032403121303120)) = box30493_10_gram185_run0 := by decide +kernel

private def box30493_10_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram185_run0.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a184819397838073985387534253))).map Grid.toRows)
private def box30493_10_gram185_run32 : Option (Grid 12) := box30493_10_gram185_run32Rows.map Grid.ofRows
private theorem box30493_10_gram185_run32_eq : (box30493_10_gram185_run0.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a184819397838073985387534253)) = box30493_10_gram185_run32 := by decide +kernel

private def box30493_10_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram185_run32.bind (run row30493Orientation.signs 21 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783))).map Grid.toRows)
private def box30493_10_gram185_run64 : Option (Grid 12) := box30493_10_gram185_run64Rows.map Grid.ofRows
private theorem box30493_10_gram185_run64_eq : (box30493_10_gram185_run32.bind (run row30493Orientation.signs 21 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783)) = box30493_10_gram185_run64 := by decide +kernel

private theorem box30493_10_gram185_run : box30493_10_gram171_right.bind (run row30493Orientation.signs 85 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a1848193978380739853875342538492439260725072876275626152913295719731763192314231403174217120312042108653915361532153b072635298328632953270325032403121303120) = box30493_10_gram185_run64 :=
  run_from_eq row30493Orientation.signs 32 53 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a1848193978380739853875342538492439260725072876275626152913295719731763192314231403174217120312042108653915361532153b072635298328632953270325032403121303120 box30493_10_gram185_run0_eq (run_from_eq row30493Orientation.signs 32 21 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a184819397838073985387534253 box30493_10_gram185_run32_eq (box30493_10_gram185_run64_eq))

def box30493_10_gram185 : Tree 12 := .close 85 0x81baa1b4a1b38173b163b8538753756276b163b1b371b361b860b59671b5b975b475b075b1a4a1b39783b16395715471a34174508720b59674b5b975b475b375b1a497838073749243925431b4507450872043105497b596b975b075a1848193978380739853875342538492439260725072876275626152913295719731763192314231403174217120312042108653915361532153b072635298328632953270325032403121303120
private theorem box30493_10_gram185_checked : box30493_10_gram185.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram171_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram185_run (by decide +kernel)

def box30493_10_gram171 : Tree 12 := .split 1 0x3265 2 3 (118915656391710) box30493_10_gram172 box30493_10_gram185
private theorem box30493_10_gram171_checked : box30493_10_gram171.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram169_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram171_run box30493_10_gram171_left_eq box30493_10_gram171_right_eq box30493_10_gram172_checked box30493_10_gram185_checked

def box30493_10_gram169 : Tree 12 := .split 2 0x32652153 3 5 (-93197953583197) box30493_10_gram170 box30493_10_gram171
theorem box30493_10_gram169_checked : box30493_10_gram169.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram168_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram169_run box30493_10_gram169_left_eq box30493_10_gram169_right_eq box30493_10_gram170_checked box30493_10_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
