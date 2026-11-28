module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram102_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_13_gram103_run0 : Option (Grid 12) := box18909_13_gram103_run0Rows.map Grid.ofRows
private theorem box18909_13_gram103_run0_eq : (box18909_13_gram102_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_13_gram103_run0 := by decide +kernel

private theorem box18909_13_gram103_run : box18909_13_gram102_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_13_gram103_run0 :=
  box18909_13_gram103_run0_eq

private def box18909_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram103_run0 0 0 1 9 (56644980149177) false).map Grid.toRows)
private def box18909_13_gram103_left : Option (Grid 12) := box18909_13_gram103_leftRows.map Grid.ofRows
private theorem box18909_13_gram103_left_eq : splitChild? row18909Orientation.signs box18909_13_gram103_run0 0 0 1 9 (56644980149177) false = box18909_13_gram103_left := by decide +kernel

private def box18909_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram103_run0 0 0 1 9 (56644980149177) true).map Grid.toRows)
private def box18909_13_gram103_right : Option (Grid 12) := box18909_13_gram103_rightRows.map Grid.ofRows
private theorem box18909_13_gram103_right_eq : splitChild? row18909Orientation.signs box18909_13_gram103_run0 0 0 1 9 (56644980149177) true = box18909_13_gram103_right := by decide +kernel

private def box18909_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram103_left.bind (run row18909Orientation.signs 3 0x215361945391))).map Grid.toRows)
private def box18909_13_gram104_run0 : Option (Grid 12) := box18909_13_gram104_run0Rows.map Grid.ofRows
private theorem box18909_13_gram104_run0_eq : (box18909_13_gram103_left.bind (run row18909Orientation.signs 3 0x215361945391)) = box18909_13_gram104_run0 := by decide +kernel

private theorem box18909_13_gram104_run : box18909_13_gram103_left.bind (run row18909Orientation.signs 3 0x215361945391) = box18909_13_gram104_run0 :=
  box18909_13_gram104_run0_eq

private def box18909_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram104_run0 0 0 3 9 (-46198084718756) false).map Grid.toRows)
private def box18909_13_gram104_left : Option (Grid 12) := box18909_13_gram104_leftRows.map Grid.ofRows
private theorem box18909_13_gram104_left_eq : splitChild? row18909Orientation.signs box18909_13_gram104_run0 0 0 3 9 (-46198084718756) false = box18909_13_gram104_left := by decide +kernel

private def box18909_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram104_run0 0 0 3 9 (-46198084718756) true).map Grid.toRows)
private def box18909_13_gram104_right : Option (Grid 12) := box18909_13_gram104_rightRows.map Grid.ofRows
private theorem box18909_13_gram104_right_eq : splitChild? row18909Orientation.signs box18909_13_gram104_run0 0 0 3 9 (-46198084718756) true = box18909_13_gram104_right := by decide +kernel

private def box18909_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram104_left.bind (run row18909Orientation.signs 2 0x63979031))).map Grid.toRows)
private def box18909_13_gram105_run0 : Option (Grid 12) := box18909_13_gram105_run0Rows.map Grid.ofRows
private theorem box18909_13_gram105_run0_eq : (box18909_13_gram104_left.bind (run row18909Orientation.signs 2 0x63979031)) = box18909_13_gram105_run0 := by decide +kernel

private theorem box18909_13_gram105_run : box18909_13_gram104_left.bind (run row18909Orientation.signs 2 0x63979031) = box18909_13_gram105_run0 :=
  box18909_13_gram105_run0_eq

private def box18909_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram105_run0 0 0 5 9 (18485581652809) false).map Grid.toRows)
private def box18909_13_gram105_left : Option (Grid 12) := box18909_13_gram105_leftRows.map Grid.ofRows
private theorem box18909_13_gram105_left_eq : splitChild? row18909Orientation.signs box18909_13_gram105_run0 0 0 5 9 (18485581652809) false = box18909_13_gram105_left := by decide +kernel

private def box18909_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram105_run0 0 0 5 9 (18485581652809) true).map Grid.toRows)
private def box18909_13_gram105_right : Option (Grid 12) := box18909_13_gram105_rightRows.map Grid.ofRows
private theorem box18909_13_gram105_right_eq : splitChild? row18909Orientation.signs box18909_13_gram105_run0 0 0 5 9 (18485581652809) true = box18909_13_gram105_right := by decide +kernel

private def box18909_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram105_left.bind (run row18909Orientation.signs 14 0x76937293619372532153639263906092213032104395925354915391))).map Grid.toRows)
private def box18909_13_gram106_run0 : Option (Grid 12) := box18909_13_gram106_run0Rows.map Grid.ofRows
private theorem box18909_13_gram106_run0_eq : (box18909_13_gram105_left.bind (run row18909Orientation.signs 14 0x76937293619372532153639263906092213032104395925354915391)) = box18909_13_gram106_run0 := by decide +kernel

private theorem box18909_13_gram106_run : box18909_13_gram105_left.bind (run row18909Orientation.signs 14 0x76937293619372532153639263906092213032104395925354915391) = box18909_13_gram106_run0 :=
  box18909_13_gram106_run0_eq

private def box18909_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram106_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram106_left : Option (Grid 12) := box18909_13_gram106_leftRows.map Grid.ofRows
private theorem box18909_13_gram106_left_eq : splitChild? row18909Orientation.signs box18909_13_gram106_run0 0 0 1 9 (42163636125752) false = box18909_13_gram106_left := by decide +kernel

private def box18909_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram106_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram106_right : Option (Grid 12) := box18909_13_gram106_rightRows.map Grid.ofRows
private theorem box18909_13_gram106_right_eq : splitChild? row18909Orientation.signs box18909_13_gram106_run0 0 0 1 9 (42163636125752) true = box18909_13_gram106_right := by decide +kernel

private def box18909_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram106_left.bind (run row18909Orientation.signs 32 0x6495215365329051405150212130321021303210213021533210649121536172769165917291213032107293925321536172769185415031213032106194215361727691549153913210))).map Grid.toRows)
private def box18909_13_gram107_run0 : Option (Grid 12) := box18909_13_gram107_run0Rows.map Grid.ofRows
private theorem box18909_13_gram107_run0_eq : (box18909_13_gram106_left.bind (run row18909Orientation.signs 32 0x6495215365329051405150212130321021303210213021533210649121536172769165917291213032107293925321536172769185415031213032106194215361727691549153913210)) = box18909_13_gram107_run0 := by decide +kernel

private def box18909_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram107_run0.bind (run row18909Orientation.signs 5 0x64952153653290514051))).map Grid.toRows)
private def box18909_13_gram107_run32 : Option (Grid 12) := box18909_13_gram107_run32Rows.map Grid.ofRows
private theorem box18909_13_gram107_run32_eq : (box18909_13_gram107_run0.bind (run row18909Orientation.signs 5 0x64952153653290514051)) = box18909_13_gram107_run32 := by decide +kernel

private theorem box18909_13_gram107_run : box18909_13_gram106_left.bind (run row18909Orientation.signs 37 0x6495215365329051405150212130321021303210213021533210649121536172769165917291213032107293925321536172769185415031213032106194215361727691549153913210) = box18909_13_gram107_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6495215365329051405150212130321021303210213021533210649121536172769165917291213032107293925321536172769185415031213032106194215361727691549153913210 box18909_13_gram107_run0_eq (box18909_13_gram107_run32_eq)

private def box18909_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram107_run32 0 0 3 9 (-55455981026970) false).map Grid.toRows)
private def box18909_13_gram107_left : Option (Grid 12) := box18909_13_gram107_leftRows.map Grid.ofRows
private theorem box18909_13_gram107_left_eq : splitChild? row18909Orientation.signs box18909_13_gram107_run32 0 0 3 9 (-55455981026970) false = box18909_13_gram107_left := by decide +kernel

private def box18909_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram107_run32 0 0 3 9 (-55455981026970) true).map Grid.toRows)
private def box18909_13_gram107_right : Option (Grid 12) := box18909_13_gram107_rightRows.map Grid.ofRows
private theorem box18909_13_gram107_right_eq : splitChild? row18909Orientation.signs box18909_13_gram107_run32 0 0 3 9 (-55455981026970) true = box18909_13_gram107_right := by decide +kernel

private def box18909_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram107_left.bind (run row18909Orientation.signs 32 0x1052504240515421502142802130321082964296869564958594983265324051854182315021213032106397829663958694819498539253215353919840854021303210))).map Grid.toRows)
private def box18909_13_gram108_run0 : Option (Grid 12) := box18909_13_gram108_run0Rows.map Grid.ofRows
private theorem box18909_13_gram108_run0_eq : (box18909_13_gram107_left.bind (run row18909Orientation.signs 32 0x1052504240515421502142802130321082964296869564958594983265324051854182315021213032106397829663958694819498539253215353919840854021303210)) = box18909_13_gram108_run0 := by decide +kernel

private def box18909_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram108_run0.bind (run row18909Orientation.signs 2 0x10525042))).map Grid.toRows)
private def box18909_13_gram108_run32 : Option (Grid 12) := box18909_13_gram108_run32Rows.map Grid.ofRows
private theorem box18909_13_gram108_run32_eq : (box18909_13_gram108_run0.bind (run row18909Orientation.signs 2 0x10525042)) = box18909_13_gram108_run32 := by decide +kernel

private theorem box18909_13_gram108_run : box18909_13_gram107_left.bind (run row18909Orientation.signs 34 0x1052504240515421502142802130321082964296869564958594983265324051854182315021213032106397829663958694819498539253215353919840854021303210) = box18909_13_gram108_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x1052504240515421502142802130321082964296869564958594983265324051854182315021213032106397829663958694819498539253215353919840854021303210 box18909_13_gram108_run0_eq (box18909_13_gram108_run32_eq)

def box18909_13_gram108 : Tree 12 := .close 34 0x1052504240515421502142802130321082964296869564958594983265324051854182315021213032106397829663958694819498539253215353919840854021303210
private theorem box18909_13_gram108_checked : box18909_13_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram108_run (by decide +kernel)

private def box18909_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram107_right.bind (run row18909Orientation.signs 20 0x82968672983287328231213032108296869586948194879372939853925321536532539185403210))).map Grid.toRows)
private def box18909_13_gram109_run0 : Option (Grid 12) := box18909_13_gram109_run0Rows.map Grid.ofRows
private theorem box18909_13_gram109_run0_eq : (box18909_13_gram107_right.bind (run row18909Orientation.signs 20 0x82968672983287328231213032108296869586948194879372939853925321536532539185403210)) = box18909_13_gram109_run0 := by decide +kernel

private theorem box18909_13_gram109_run : box18909_13_gram107_right.bind (run row18909Orientation.signs 20 0x82968672983287328231213032108296869586948194879372939853925321536532539185403210) = box18909_13_gram109_run0 :=
  box18909_13_gram109_run0_eq

def box18909_13_gram109 : Tree 12 := .close 20 0x82968672983287328231213032108296869586948194879372939853925321536532539185403210
private theorem box18909_13_gram109_checked : box18909_13_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram109_run (by decide +kernel)

def box18909_13_gram107 : Tree 12 := .split 37 0x6495215365329051405150212130321021303210213021533210649121536172769165917291213032107293925321536172769185415031213032106194215361727691549153913210 3 9 (-55455981026970) box18909_13_gram108 box18909_13_gram109
private theorem box18909_13_gram107_checked : box18909_13_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram107_run box18909_13_gram107_left_eq box18909_13_gram107_right_eq box18909_13_gram108_checked box18909_13_gram109_checked

private def box18909_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram106_right.bind (run row18909Orientation.signs 32 0x106363526152605265326591639121303210219661946493925361726352769165914391503121303210439561946593649372936193925372532153639254915391439121303210))).map Grid.toRows)
private def box18909_13_gram110_run0 : Option (Grid 12) := box18909_13_gram110_run0Rows.map Grid.ofRows
private theorem box18909_13_gram110_run0_eq : (box18909_13_gram106_right.bind (run row18909Orientation.signs 32 0x106363526152605265326591639121303210219661946493925361726352769165914391503121303210439561946593649372936193925372532153639254915391439121303210)) = box18909_13_gram110_run0 := by decide +kernel

private def box18909_13_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram110_run0.bind (run row18909Orientation.signs 4 0x1063635261526052))).map Grid.toRows)
private def box18909_13_gram110_run32 : Option (Grid 12) := box18909_13_gram110_run32Rows.map Grid.ofRows
private theorem box18909_13_gram110_run32_eq : (box18909_13_gram110_run0.bind (run row18909Orientation.signs 4 0x1063635261526052)) = box18909_13_gram110_run32 := by decide +kernel

private theorem box18909_13_gram110_run : box18909_13_gram106_right.bind (run row18909Orientation.signs 36 0x106363526152605265326591639121303210219661946493925361726352769165914391503121303210439561946593649372936193925372532153639254915391439121303210) = box18909_13_gram110_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x106363526152605265326591639121303210219661946493925361726352769165914391503121303210439561946593649372936193925372532153639254915391439121303210 box18909_13_gram110_run0_eq (box18909_13_gram110_run32_eq)

def box18909_13_gram110 : Tree 12 := .close 36 0x106363526152605265326591639121303210219661946493925361726352769165914391503121303210439561946593649372936193925372532153639254915391439121303210
private theorem box18909_13_gram110_checked : box18909_13_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram110_run (by decide +kernel)

def box18909_13_gram106 : Tree 12 := .split 14 0x76937293619372532153639263906092213032104395925354915391 1 9 (42163636125752) box18909_13_gram107 box18909_13_gram110
private theorem box18909_13_gram106_checked : box18909_13_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram106_run box18909_13_gram106_left_eq box18909_13_gram106_right_eq box18909_13_gram107_checked box18909_13_gram110_checked

private def box18909_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram105_right.bind (run row18909Orientation.signs 32 0x215363926172769121303210729392537253215361727691213032107293925372532153213032107693619321536392639021303210439592532153549153919051))).map Grid.toRows)
private def box18909_13_gram111_run0 : Option (Grid 12) := box18909_13_gram111_run0Rows.map Grid.ofRows
private theorem box18909_13_gram111_run0_eq : (box18909_13_gram105_right.bind (run row18909Orientation.signs 32 0x215363926172769121303210729392537253215361727691213032107293925372532153213032107693619321536392639021303210439592532153549153919051)) = box18909_13_gram111_run0 := by decide +kernel

private def box18909_13_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram111_run0.bind (run row18909Orientation.signs 1 0x2153))).map Grid.toRows)
private def box18909_13_gram111_run32 : Option (Grid 12) := box18909_13_gram111_run32Rows.map Grid.ofRows
private theorem box18909_13_gram111_run32_eq : (box18909_13_gram111_run0.bind (run row18909Orientation.signs 1 0x2153)) = box18909_13_gram111_run32 := by decide +kernel

private theorem box18909_13_gram111_run : box18909_13_gram105_right.bind (run row18909Orientation.signs 33 0x215363926172769121303210729392537253215361727691213032107293925372532153213032107693619321536392639021303210439592532153549153919051) = box18909_13_gram111_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x215363926172769121303210729392537253215361727691213032107293925372532153213032107693619321536392639021303210439592532153549153919051 box18909_13_gram111_run0_eq (box18909_13_gram111_run32_eq)

private def box18909_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram111_run32 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram111_left : Option (Grid 12) := box18909_13_gram111_leftRows.map Grid.ofRows
private theorem box18909_13_gram111_left_eq : splitChild? row18909Orientation.signs box18909_13_gram111_run32 0 0 1 9 (42163636125752) false = box18909_13_gram111_left := by decide +kernel

private def box18909_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram111_run32 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram111_right : Option (Grid 12) := box18909_13_gram111_rightRows.map Grid.ofRows
private theorem box18909_13_gram111_right_eq : splitChild? row18909Orientation.signs box18909_13_gram111_run32 0 0 1 9 (42163636125752) true = box18909_13_gram111_right := by decide +kernel

private def box18909_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram111_left.bind (run row18909Orientation.signs 32 0x8241423142802130812032108296429698538653215363926472743265914351925142519231865085402130531032102153617260327691659163917291925140518541823150315021723021303210619471937093215381436172769154915391439172919251903121303210))).map Grid.toRows)
private def box18909_13_gram112_run0 : Option (Grid 12) := box18909_13_gram112_run0Rows.map Grid.ofRows
private theorem box18909_13_gram112_run0_eq : (box18909_13_gram111_left.bind (run row18909Orientation.signs 32 0x8241423142802130812032108296429698538653215363926472743265914351925142519231865085402130531032102153617260327691659163917291925140518541823150315021723021303210619471937093215381436172769154915391439172919251903121303210)) = box18909_13_gram112_run0 := by decide +kernel

private def box18909_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram112_run0.bind (run row18909Orientation.signs 23 0x82414231428021308120321082964296985386532153639264727432659143519251425192318650854021305310))).map Grid.toRows)
private def box18909_13_gram112_run32 : Option (Grid 12) := box18909_13_gram112_run32Rows.map Grid.ofRows
private theorem box18909_13_gram112_run32_eq : (box18909_13_gram112_run0.bind (run row18909Orientation.signs 23 0x82414231428021308120321082964296985386532153639264727432659143519251425192318650854021305310)) = box18909_13_gram112_run32 := by decide +kernel

private theorem box18909_13_gram112_run : box18909_13_gram111_left.bind (run row18909Orientation.signs 55 0x8241423142802130812032108296429698538653215363926472743265914351925142519231865085402130531032102153617260327691659163917291925140518541823150315021723021303210619471937093215381436172769154915391439172919251903121303210) = box18909_13_gram112_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x8241423142802130812032108296429698538653215363926472743265914351925142519231865085402130531032102153617260327691659163917291925140518541823150315021723021303210619471937093215381436172769154915391439172919251903121303210 box18909_13_gram112_run0_eq (box18909_13_gram112_run32_eq)

def box18909_13_gram112 : Tree 12 := .close 55 0x8241423142802130812032108296429698538653215363926472743265914351925142519231865085402130531032102153617260327691659163917291925140518541823150315021723021303210619471937093215381436172769154915391439172919251903121303210
private theorem box18909_13_gram112_checked : box18909_13_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram112_run (by decide +kernel)

private def box18909_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram111_right.bind (run row18909Orientation.signs 12 0x953292615321213032102196619464939253617276915391))).map Grid.toRows)
private def box18909_13_gram113_run0 : Option (Grid 12) := box18909_13_gram113_run0Rows.map Grid.ofRows
private theorem box18909_13_gram113_run0_eq : (box18909_13_gram111_right.bind (run row18909Orientation.signs 12 0x953292615321213032102196619464939253617276915391)) = box18909_13_gram113_run0 := by decide +kernel

private theorem box18909_13_gram113_run : box18909_13_gram111_right.bind (run row18909Orientation.signs 12 0x953292615321213032102196619464939253617276915391) = box18909_13_gram113_run0 :=
  box18909_13_gram113_run0_eq

def box18909_13_gram113 : Tree 12 := .close 12 0x953292615321213032102196619464939253617276915391
private theorem box18909_13_gram113_checked : box18909_13_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram113_run (by decide +kernel)

def box18909_13_gram111 : Tree 12 := .split 33 0x215363926172769121303210729392537253215361727691213032107293925372532153213032107693619321536392639021303210439592532153549153919051 1 9 (42163636125752) box18909_13_gram112 box18909_13_gram113
private theorem box18909_13_gram111_checked : box18909_13_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram111_run box18909_13_gram111_left_eq box18909_13_gram111_right_eq box18909_13_gram112_checked box18909_13_gram113_checked

def box18909_13_gram105 : Tree 12 := .split 2 0x63979031 5 9 (18485581652809) box18909_13_gram106 box18909_13_gram111
private theorem box18909_13_gram105_checked : box18909_13_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram105_run box18909_13_gram105_left_eq box18909_13_gram105_right_eq box18909_13_gram106_checked box18909_13_gram111_checked

private def box18909_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram104_right.bind (run row18909Orientation.signs 32 0x72532130321021536172769121303210729372532153617276912130321072936193765372532153639274919231639021303210719392532153605253919031502121303210))).map Grid.toRows)
private def box18909_13_gram114_run0 : Option (Grid 12) := box18909_13_gram114_run0Rows.map Grid.ofRows
private theorem box18909_13_gram114_run0_eq : (box18909_13_gram104_right.bind (run row18909Orientation.signs 32 0x72532130321021536172769121303210729372532153617276912130321072936193765372532153639274919231639021303210719392532153605253919031502121303210)) = box18909_13_gram114_run0 := by decide +kernel

private def box18909_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram114_run0.bind (run row18909Orientation.signs 3 0x725321303210))).map Grid.toRows)
private def box18909_13_gram114_run32 : Option (Grid 12) := box18909_13_gram114_run32Rows.map Grid.ofRows
private theorem box18909_13_gram114_run32_eq : (box18909_13_gram114_run0.bind (run row18909Orientation.signs 3 0x725321303210)) = box18909_13_gram114_run32 := by decide +kernel

private theorem box18909_13_gram114_run : box18909_13_gram104_right.bind (run row18909Orientation.signs 35 0x72532130321021536172769121303210729372532153617276912130321072936193765372532153639274919231639021303210719392532153605253919031502121303210) = box18909_13_gram114_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x72532130321021536172769121303210729372532153617276912130321072936193765372532153639274919231639021303210719392532153605253919031502121303210 box18909_13_gram114_run0_eq (box18909_13_gram114_run32_eq)

private def box18909_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram114_run32 0 0 5 9 (18485581652809) false).map Grid.toRows)
private def box18909_13_gram114_left : Option (Grid 12) := box18909_13_gram114_leftRows.map Grid.ofRows
private theorem box18909_13_gram114_left_eq : splitChild? row18909Orientation.signs box18909_13_gram114_run32 0 0 5 9 (18485581652809) false = box18909_13_gram114_left := by decide +kernel

private def box18909_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram114_run32 0 0 5 9 (18485581652809) true).map Grid.toRows)
private def box18909_13_gram114_right : Option (Grid 12) := box18909_13_gram114_rightRows.map Grid.ofRows
private theorem box18909_13_gram114_right_eq : splitChild? row18909Orientation.signs box18909_13_gram114_run32 0 0 5 9 (18485581652809) true = box18909_13_gram114_right := by decide +kernel

private def box18909_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram114_left.bind (run row18909Orientation.signs 11 0x21303210925321536172539185414231429643955491))).map Grid.toRows)
private def box18909_13_gram115_run0 : Option (Grid 12) := box18909_13_gram115_run0Rows.map Grid.ofRows
private theorem box18909_13_gram115_run0_eq : (box18909_13_gram114_left.bind (run row18909Orientation.signs 11 0x21303210925321536172539185414231429643955491)) = box18909_13_gram115_run0 := by decide +kernel

private theorem box18909_13_gram115_run : box18909_13_gram114_left.bind (run row18909Orientation.signs 11 0x21303210925321536172539185414231429643955491) = box18909_13_gram115_run0 :=
  box18909_13_gram115_run0_eq

private def box18909_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram115_run0 0 0 1 9 (42163636125752) false).map Grid.toRows)
private def box18909_13_gram115_left : Option (Grid 12) := box18909_13_gram115_leftRows.map Grid.ofRows
private theorem box18909_13_gram115_left_eq : splitChild? row18909Orientation.signs box18909_13_gram115_run0 0 0 1 9 (42163636125752) false = box18909_13_gram115_left := by decide +kernel

private def box18909_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram115_run0 0 0 1 9 (42163636125752) true).map Grid.toRows)
private def box18909_13_gram115_right : Option (Grid 12) := box18909_13_gram115_rightRows.map Grid.ofRows
private theorem box18909_13_gram115_right_eq : splitChild? row18909Orientation.signs box18909_13_gram115_run0 0 0 1 9 (42163636125752) true = box18909_13_gram115_right := by decide +kernel

private def box18909_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram115_left.bind (run row18909Orientation.signs 32 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a5639593757593729392532153639260926172769165917251905140519231503153215021213032109375619475937293719392532153617276915491539172919231))).map Grid.toRows)
private def box18909_13_gram116_run0 : Option (Grid 12) := box18909_13_gram116_run0Rows.map Grid.ofRows
private theorem box18909_13_gram116_run0_eq : (box18909_13_gram115_left.bind (run row18909Orientation.signs 32 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a5639593757593729392532153639260926172769165917251905140519231503153215021213032109375619475937293719392532153617276915491539172919231)) = box18909_13_gram116_run0 := by decide +kernel

private def box18909_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram116_run0.bind (run row18909Orientation.signs 25 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a56395))).map Grid.toRows)
private def box18909_13_gram116_run32 : Option (Grid 12) := box18909_13_gram116_run32Rows.map Grid.ofRows
private theorem box18909_13_gram116_run32_eq : (box18909_13_gram116_run0.bind (run row18909Orientation.signs 25 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a56395)) = box18909_13_gram116_run32 := by decide +kernel

private theorem box18909_13_gram116_run : box18909_13_gram115_left.bind (run row18909Orientation.signs 57 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a5639593757593729392532153639260926172769165917251905140519231503153215021213032109375619475937293719392532153617276915491539172919231) = box18909_13_gram116_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a5639593757593729392532153639260926172769165917251905140519231503153215021213032109375619475937293719392532153617276915491539172919231 box18909_13_gram116_run0_eq (box18909_13_gram116_run32_eq)

def box18909_13_gram116 : Tree 12 := .close 57 0x85208296869585739853925387629532769165917291863192318231532150218650854081402130321082b6b296b9a5639593757593729392532153639260926172769165917251905140519231503153215021213032109375619475937293719392532153617276915491539172919231
private theorem box18909_13_gram116_checked : box18909_13_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram116_run (by decide +kernel)

private def box18909_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram115_right.bind (run row18909Orientation.signs 5 0x31202196619464727491))).map Grid.toRows)
private def box18909_13_gram117_run0 : Option (Grid 12) := box18909_13_gram117_run0Rows.map Grid.ofRows
private theorem box18909_13_gram117_run0_eq : (box18909_13_gram115_right.bind (run row18909Orientation.signs 5 0x31202196619464727491)) = box18909_13_gram117_run0 := by decide +kernel

private theorem box18909_13_gram117_run : box18909_13_gram115_right.bind (run row18909Orientation.signs 5 0x31202196619464727491) = box18909_13_gram117_run0 :=
  box18909_13_gram117_run0_eq

def box18909_13_gram117 : Tree 12 := .close 5 0x31202196619464727491
private theorem box18909_13_gram117_checked : box18909_13_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram117_run (by decide +kernel)

def box18909_13_gram115 : Tree 12 := .split 11 0x21303210925321536172539185414231429643955491 1 9 (42163636125752) box18909_13_gram116 box18909_13_gram117
private theorem box18909_13_gram115_checked : box18909_13_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram115_run box18909_13_gram115_left_eq box18909_13_gram115_right_eq box18909_13_gram116_checked box18909_13_gram117_checked

private def box18909_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram114_right.bind (run row18909Orientation.signs 32 0x8296985392539832539185418631923182315321213032108296219663958694619454939853925381436392617291327691549153917291854198319231432121305310321042966495439561945493729392532153814364726172913276916591549153917291923143215021213053103210429643957293925321536472617291327691729154319231423143215021213053103210429672939253215364726172769172919231423150315021213032104296439572939253215361727691649154915391923121303210))).map Grid.toRows)
private def box18909_13_gram118_run0 : Option (Grid 12) := box18909_13_gram118_run0Rows.map Grid.ofRows
private theorem box18909_13_gram118_run0_eq : (box18909_13_gram114_right.bind (run row18909Orientation.signs 32 0x8296985392539832539185418631923182315321213032108296219663958694619454939853925381436392617291327691549153917291854198319231432121305310321042966495439561945493729392532153814364726172913276916591549153917291923143215021213053103210429643957293925321536472617291327691729154319231423143215021213053103210429672939253215364726172769172919231423150315021213032104296439572939253215361727691649154915391923121303210)) = box18909_13_gram118_run0 := by decide +kernel

private def box18909_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram118_run0.bind (run row18909Orientation.signs 32 0x82969853925398325391854186319231823153212130321082962196639586946194549398539253814363926172913276915491539172918541983192314321213053103210429664954395619454937293925321538143647261729132769165915491539172919231432150212130531032104296439572939253215364726172913276917291543192314231))).map Grid.toRows)
private def box18909_13_gram118_run32 : Option (Grid 12) := box18909_13_gram118_run32Rows.map Grid.ofRows
private theorem box18909_13_gram118_run32_eq : (box18909_13_gram118_run0.bind (run row18909Orientation.signs 32 0x82969853925398325391854186319231823153212130321082962196639586946194549398539253814363926172913276915491539172918541983192314321213053103210429664954395619454937293925321538143647261729132769165915491539172919231432150212130531032104296439572939253215364726172913276917291543192314231)) = box18909_13_gram118_run32 := by decide +kernel

private def box18909_13_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram118_run32.bind (run row18909Orientation.signs 32 0x829698539253983253918541863192318231532121303210829621966395869461945493985392538143639261729132769154915391729185419831923143212130531032104296649543956194))).map Grid.toRows)
private def box18909_13_gram118_run64 : Option (Grid 12) := box18909_13_gram118_run64Rows.map Grid.ofRows
private theorem box18909_13_gram118_run64_eq : (box18909_13_gram118_run32.bind (run row18909Orientation.signs 32 0x829698539253983253918541863192318231532121303210829621966395869461945493985392538143639261729132769154915391729185419831923143212130531032104296649543956194)) = box18909_13_gram118_run64 := by decide +kernel

private def box18909_13_gram118_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram118_run64.bind (run row18909Orientation.signs 7 0x8296985392539832539185418631))).map Grid.toRows)
private def box18909_13_gram118_run96 : Option (Grid 12) := box18909_13_gram118_run96Rows.map Grid.ofRows
private theorem box18909_13_gram118_run96_eq : (box18909_13_gram118_run64.bind (run row18909Orientation.signs 7 0x8296985392539832539185418631)) = box18909_13_gram118_run96 := by decide +kernel

private theorem box18909_13_gram118_run : box18909_13_gram114_right.bind (run row18909Orientation.signs 103 0x8296985392539832539185418631923182315321213032108296219663958694619454939853925381436392617291327691549153917291854198319231432121305310321042966495439561945493729392532153814364726172913276916591549153917291923143215021213053103210429643957293925321536472617291327691729154319231423143215021213053103210429672939253215364726172769172919231423150315021213032104296439572939253215361727691649154915391923121303210) = box18909_13_gram118_run96 :=
  run_from_eq row18909Orientation.signs 32 71 0x8296985392539832539185418631923182315321213032108296219663958694619454939853925381436392617291327691549153917291854198319231432121305310321042966495439561945493729392532153814364726172913276916591549153917291923143215021213053103210429643957293925321536472617291327691729154319231423143215021213053103210429672939253215364726172769172919231423150315021213032104296439572939253215361727691649154915391923121303210 box18909_13_gram118_run0_eq (run_from_eq row18909Orientation.signs 32 39 0x82969853925398325391854186319231823153212130321082962196639586946194549398539253814363926172913276915491539172918541983192314321213053103210429664954395619454937293925321538143647261729132769165915491539172919231432150212130531032104296439572939253215364726172913276917291543192314231 box18909_13_gram118_run32_eq (run_from_eq row18909Orientation.signs 32 7 0x829698539253983253918541863192318231532121303210829621966395869461945493985392538143639261729132769154915391729185419831923143212130531032104296649543956194 box18909_13_gram118_run64_eq (box18909_13_gram118_run96_eq)))

def box18909_13_gram118 : Tree 12 := .close 103 0x8296985392539832539185418631923182315321213032108296219663958694619454939853925381436392617291327691549153917291854198319231432121305310321042966495439561945493729392532153814364726172913276916591549153917291923143215021213053103210429643957293925321536472617291327691729154319231423143215021213053103210429672939253215364726172769172919231423150315021213032104296439572939253215361727691649154915391923121303210
private theorem box18909_13_gram118_checked : box18909_13_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram118_run (by decide +kernel)

def box18909_13_gram114 : Tree 12 := .split 35 0x72532130321021536172769121303210729372532153617276912130321072936193765372532153639274919231639021303210719392532153605253919031502121303210 5 9 (18485581652809) box18909_13_gram115 box18909_13_gram118
private theorem box18909_13_gram114_checked : box18909_13_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram104_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram114_run box18909_13_gram114_left_eq box18909_13_gram114_right_eq box18909_13_gram115_checked box18909_13_gram118_checked

def box18909_13_gram104 : Tree 12 := .split 3 0x215361945391 3 9 (-46198084718756) box18909_13_gram105 box18909_13_gram114
private theorem box18909_13_gram104_checked : box18909_13_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram104_run box18909_13_gram104_left_eq box18909_13_gram104_right_eq box18909_13_gram105_checked box18909_13_gram114_checked

private def box18909_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram103_right.bind (run row18909Orientation.signs 4 0x4395215354915391))).map Grid.toRows)
private def box18909_13_gram119_run0 : Option (Grid 12) := box18909_13_gram119_run0Rows.map Grid.ofRows
private theorem box18909_13_gram119_run0_eq : (box18909_13_gram103_right.bind (run row18909Orientation.signs 4 0x4395215354915391)) = box18909_13_gram119_run0 := by decide +kernel

private theorem box18909_13_gram119_run : box18909_13_gram103_right.bind (run row18909Orientation.signs 4 0x4395215354915391) = box18909_13_gram119_run0 :=
  box18909_13_gram119_run0_eq

private def box18909_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram119_run0 0 0 3 9 (-46198084718756) false).map Grid.toRows)
private def box18909_13_gram119_left : Option (Grid 12) := box18909_13_gram119_leftRows.map Grid.ofRows
private theorem box18909_13_gram119_left_eq : splitChild? row18909Orientation.signs box18909_13_gram119_run0 0 0 3 9 (-46198084718756) false = box18909_13_gram119_left := by decide +kernel

private def box18909_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram119_run0 0 0 3 9 (-46198084718756) true).map Grid.toRows)
private def box18909_13_gram119_right : Option (Grid 12) := box18909_13_gram119_rightRows.map Grid.ofRows
private theorem box18909_13_gram119_right_eq : splitChild? row18909Orientation.signs box18909_13_gram119_run0 0 0 3 9 (-46198084718756) true = box18909_13_gram119_right := by decide +kernel

private def box18909_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram119_left.bind (run row18909Orientation.signs 10 0x2153639021303210609292532153539143919031))).map Grid.toRows)
private def box18909_13_gram120_run0 : Option (Grid 12) := box18909_13_gram120_run0Rows.map Grid.ofRows
private theorem box18909_13_gram120_run0_eq : (box18909_13_gram119_left.bind (run row18909Orientation.signs 10 0x2153639021303210609292532153539143919031)) = box18909_13_gram120_run0 := by decide +kernel

private theorem box18909_13_gram120_run : box18909_13_gram119_left.bind (run row18909Orientation.signs 10 0x2153639021303210609292532153539143919031) = box18909_13_gram120_run0 :=
  box18909_13_gram120_run0_eq

private def box18909_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram120_run0 0 0 5 9 (18485581652809) false).map Grid.toRows)
private def box18909_13_gram120_left : Option (Grid 12) := box18909_13_gram120_leftRows.map Grid.ofRows
private theorem box18909_13_gram120_left_eq : splitChild? row18909Orientation.signs box18909_13_gram120_run0 0 0 5 9 (18485581652809) false = box18909_13_gram120_left := by decide +kernel

private def box18909_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram120_run0 0 0 5 9 (18485581652809) true).map Grid.toRows)
private def box18909_13_gram120_right : Option (Grid 12) := box18909_13_gram120_rightRows.map Grid.ofRows
private theorem box18909_13_gram120_right_eq : splitChild? row18909Orientation.signs box18909_13_gram120_run0 0 0 5 9 (18485581652809) true = box18909_13_gram120_right := by decide +kernel

private def box18909_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram120_left.bind (run row18909Orientation.signs 21 0x916561946193645363526532659163913210619465936493619321536392213032109253215353913210))).map Grid.toRows)
private def box18909_13_gram121_run0 : Option (Grid 12) := box18909_13_gram121_run0Rows.map Grid.ofRows
private theorem box18909_13_gram121_run0_eq : (box18909_13_gram120_left.bind (run row18909Orientation.signs 21 0x916561946193645363526532659163913210619465936493619321536392213032109253215353913210)) = box18909_13_gram121_run0 := by decide +kernel

private theorem box18909_13_gram121_run : box18909_13_gram120_left.bind (run row18909Orientation.signs 21 0x916561946193645363526532659163913210619465936493619321536392213032109253215353913210) = box18909_13_gram121_run0 :=
  box18909_13_gram121_run0_eq

def box18909_13_gram121 : Tree 12 := .close 21 0x916561946193645363526532659163913210619465936493619321536392213032109253215353913210
private theorem box18909_13_gram121_checked : box18909_13_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram121_run (by decide +kernel)

private def box18909_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram120_right.bind (run row18909Orientation.signs 19 0x6321213032102196639561956194645361526532659163916194659364936193639232109253))).map Grid.toRows)
private def box18909_13_gram122_run0 : Option (Grid 12) := box18909_13_gram122_run0Rows.map Grid.ofRows
private theorem box18909_13_gram122_run0_eq : (box18909_13_gram120_right.bind (run row18909Orientation.signs 19 0x6321213032102196639561956194645361526532659163916194659364936193639232109253)) = box18909_13_gram122_run0 := by decide +kernel

private theorem box18909_13_gram122_run : box18909_13_gram120_right.bind (run row18909Orientation.signs 19 0x6321213032102196639561956194645361526532659163916194659364936193639232109253) = box18909_13_gram122_run0 :=
  box18909_13_gram122_run0_eq

def box18909_13_gram122 : Tree 12 := .close 19 0x6321213032102196639561956194645361526532659163916194659364936193639232109253
private theorem box18909_13_gram122_checked : box18909_13_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram120_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram122_run (by decide +kernel)

def box18909_13_gram120 : Tree 12 := .split 10 0x2153639021303210609292532153539143919031 5 9 (18485581652809) box18909_13_gram121 box18909_13_gram122
private theorem box18909_13_gram120_checked : box18909_13_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram119_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram120_run box18909_13_gram120_left_eq box18909_13_gram120_right_eq box18909_13_gram121_checked box18909_13_gram122_checked

private def box18909_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram119_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210))).map Grid.toRows)
private def box18909_13_gram123_run0 : Option (Grid 12) := box18909_13_gram123_run0Rows.map Grid.ofRows
private theorem box18909_13_gram123_run0_eq : (box18909_13_gram119_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210)) = box18909_13_gram123_run0 := by decide +kernel

private theorem box18909_13_gram123_run : box18909_13_gram119_right.bind (run row18909Orientation.signs 9 0x639060923210925321534391903121303210) = box18909_13_gram123_run0 :=
  box18909_13_gram123_run0_eq

private def box18909_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram123_run0 0 0 5 9 (18485581652809) false).map Grid.toRows)
private def box18909_13_gram123_left : Option (Grid 12) := box18909_13_gram123_leftRows.map Grid.ofRows
private theorem box18909_13_gram123_left_eq : splitChild? row18909Orientation.signs box18909_13_gram123_run0 0 0 5 9 (18485581652809) false = box18909_13_gram123_left := by decide +kernel

private def box18909_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram123_run0 0 0 5 9 (18485581652809) true).map Grid.toRows)
private def box18909_13_gram123_right : Option (Grid 12) := box18909_13_gram123_rightRows.map Grid.ofRows
private theorem box18909_13_gram123_right_eq : splitChild? row18909Orientation.signs box18909_13_gram123_run0 0 0 5 9 (18485581652809) true = box18909_13_gram123_right := by decide +kernel

private def box18909_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram123_left.bind (run row18909Orientation.signs 32 0x106363526152605265326591639150312130321021969375619465936493619392536352539193756594759365936493639253915471719593757593925354915391))).map Grid.toRows)
private def box18909_13_gram124_run0 : Option (Grid 12) := box18909_13_gram124_run0Rows.map Grid.ofRows
private theorem box18909_13_gram124_run0_eq : (box18909_13_gram123_left.bind (run row18909Orientation.signs 32 0x106363526152605265326591639150312130321021969375619465936493619392536352539193756594759365936493639253915471719593757593925354915391)) = box18909_13_gram124_run0 := by decide +kernel

private def box18909_13_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram124_run0.bind (run row18909Orientation.signs 1 0x1063))).map Grid.toRows)
private def box18909_13_gram124_run32 : Option (Grid 12) := box18909_13_gram124_run32Rows.map Grid.ofRows
private theorem box18909_13_gram124_run32_eq : (box18909_13_gram124_run0.bind (run row18909Orientation.signs 1 0x1063)) = box18909_13_gram124_run32 := by decide +kernel

private theorem box18909_13_gram124_run : box18909_13_gram123_left.bind (run row18909Orientation.signs 33 0x106363526152605265326591639150312130321021969375619465936493619392536352539193756594759365936493639253915471719593757593925354915391) = box18909_13_gram124_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x106363526152605265326591639150312130321021969375619465936493619392536352539193756594759365936493639253915471719593757593925354915391 box18909_13_gram124_run0_eq (box18909_13_gram124_run32_eq)

def box18909_13_gram124 : Tree 12 := .close 33 0x106363526152605265326591639150312130321021969375619465936493619392536352539193756594759365936493639253915471719593757593925354915391
private theorem box18909_13_gram124_checked : box18909_13_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram124_run (by decide +kernel)

private def box18909_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram123_right.bind (run row18909Orientation.signs 6 0x619465936493619363929253))).map Grid.toRows)
private def box18909_13_gram125_run0 : Option (Grid 12) := box18909_13_gram125_run0Rows.map Grid.ofRows
private theorem box18909_13_gram125_run0_eq : (box18909_13_gram123_right.bind (run row18909Orientation.signs 6 0x619465936493619363929253)) = box18909_13_gram125_run0 := by decide +kernel

private theorem box18909_13_gram125_run : box18909_13_gram123_right.bind (run row18909Orientation.signs 6 0x619465936493619363929253) = box18909_13_gram125_run0 :=
  box18909_13_gram125_run0_eq

private def box18909_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram125_run0 0 0 1 9 (71126324172602) false).map Grid.toRows)
private def box18909_13_gram125_left : Option (Grid 12) := box18909_13_gram125_leftRows.map Grid.ofRows
private theorem box18909_13_gram125_left_eq : splitChild? row18909Orientation.signs box18909_13_gram125_run0 0 0 1 9 (71126324172602) false = box18909_13_gram125_left := by decide +kernel

private def box18909_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_13_gram125_run0 0 0 1 9 (71126324172602) true).map Grid.toRows)
private def box18909_13_gram125_right : Option (Grid 12) := box18909_13_gram125_rightRows.map Grid.ofRows
private theorem box18909_13_gram125_right_eq : splitChild? row18909Orientation.signs box18909_13_gram125_run0 0 0 1 9 (71126324172602) true = box18909_13_gram125_right := by decide +kernel

private def box18909_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram125_left.bind (run row18909Orientation.signs 18 0x964264326391926142314321213032104296219661946493619392536352659153914391))).map Grid.toRows)
private def box18909_13_gram126_run0 : Option (Grid 12) := box18909_13_gram126_run0Rows.map Grid.ofRows
private theorem box18909_13_gram126_run0_eq : (box18909_13_gram125_left.bind (run row18909Orientation.signs 18 0x964264326391926142314321213032104296219661946493619392536352659153914391)) = box18909_13_gram126_run0 := by decide +kernel

private theorem box18909_13_gram126_run : box18909_13_gram125_left.bind (run row18909Orientation.signs 18 0x964264326391926142314321213032104296219661946493619392536352659153914391) = box18909_13_gram126_run0 :=
  box18909_13_gram126_run0_eq

def box18909_13_gram126 : Tree 12 := .close 18 0x964264326391926142314321213032104296219661946493619392536352659153914391
private theorem box18909_13_gram126_checked : box18909_13_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box18909_13_gram126_run (by decide +kernel)

private def box18909_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram125_right.bind (run row18909Orientation.signs 18 0x763176216321213032102196719561947593649372936193925372536352659153914391))).map Grid.toRows)
private def box18909_13_gram127_run0 : Option (Grid 12) := box18909_13_gram127_run0Rows.map Grid.ofRows
private theorem box18909_13_gram127_run0_eq : (box18909_13_gram125_right.bind (run row18909Orientation.signs 18 0x763176216321213032102196719561947593649372936193925372536352659153914391)) = box18909_13_gram127_run0 := by decide +kernel

private theorem box18909_13_gram127_run : box18909_13_gram125_right.bind (run row18909Orientation.signs 18 0x763176216321213032102196719561947593649372936193925372536352659153914391) = box18909_13_gram127_run0 :=
  box18909_13_gram127_run0_eq

def box18909_13_gram127 : Tree 12 := .close 18 0x763176216321213032102196719561947593649372936193925372536352659153914391
private theorem box18909_13_gram127_checked : box18909_13_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram127_run (by decide +kernel)

def box18909_13_gram125 : Tree 12 := .split 6 0x619465936493619363929253 1 9 (71126324172602) box18909_13_gram126 box18909_13_gram127
private theorem box18909_13_gram125_checked : box18909_13_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram125_run box18909_13_gram125_left_eq box18909_13_gram125_right_eq box18909_13_gram126_checked box18909_13_gram127_checked

def box18909_13_gram123 : Tree 12 := .split 9 0x639060923210925321534391903121303210 5 9 (18485581652809) box18909_13_gram124 box18909_13_gram125
private theorem box18909_13_gram123_checked : box18909_13_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram119_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram123_run box18909_13_gram123_left_eq box18909_13_gram123_right_eq box18909_13_gram124_checked box18909_13_gram125_checked

def box18909_13_gram119 : Tree 12 := .split 4 0x4395215354915391 3 9 (-46198084718756) box18909_13_gram120 box18909_13_gram123
private theorem box18909_13_gram119_checked : box18909_13_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box18909_13_gram119_run box18909_13_gram119_left_eq box18909_13_gram119_right_eq box18909_13_gram120_checked box18909_13_gram123_checked

def box18909_13_gram103 : Tree 12 := .split 1 0x9051 1 9 (56644980149177) box18909_13_gram104 box18909_13_gram119
theorem box18909_13_gram103_checked : box18909_13_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box18909_13_gram103_run box18909_13_gram103_left_eq box18909_13_gram103_right_eq box18909_13_gram104_checked box18909_13_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
