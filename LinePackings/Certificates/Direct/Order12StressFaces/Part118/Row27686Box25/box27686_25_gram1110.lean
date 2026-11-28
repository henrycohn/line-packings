module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1102_right.bind (run row27686Orientation.signs 3 0x637275a13210))).map Grid.toRows)
private def box27686_25_gram1110_run0 : Option (Grid 12) := box27686_25_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1110_run0_eq : (box27686_25_gram1102_right.bind (run row27686Orientation.signs 3 0x637275a13210)) = box27686_25_gram1110_run0 := by decide +kernel

private theorem box27686_25_gram1110_run : box27686_25_gram1102_right.bind (run row27686Orientation.signs 3 0x637275a13210) = box27686_25_gram1110_run0 :=
  box27686_25_gram1110_run0_eq

private def box27686_25_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1110_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram1110_left : Option (Grid 12) := box27686_25_gram1110_leftRows.map Grid.ofRows
private theorem box27686_25_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1110_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1110_left := by decide +kernel

private def box27686_25_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1110_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram1110_right : Option (Grid 12) := box27686_25_gram1110_rightRows.map Grid.ofRows
private theorem box27686_25_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1110_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1110_right := by decide +kernel

private def box27686_25_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1110_left.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a521737032a6212130321061a5a273a62121303210a2732173615221303210527321732130321021737653a3715371))).map Grid.toRows)
private def box27686_25_gram1111_run0 : Option (Grid 12) := box27686_25_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1111_run0_eq : (box27686_25_gram1110_left.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a521737032a6212130321061a5a273a62121303210a2732173615221303210527321732130321021737653a3715371)) = box27686_25_gram1111_run0 := by decide +kernel

private def box27686_25_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1111_run0.bind (run row27686Orientation.signs 11 0x61a5a621321061a5a273a6212130321061a5a2732173))).map Grid.toRows)
private def box27686_25_gram1111_run32 : Option (Grid 12) := box27686_25_gram1111_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1111_run32_eq : (box27686_25_gram1111_run0.bind (run row27686Orientation.signs 11 0x61a5a621321061a5a273a6212130321061a5a2732173)) = box27686_25_gram1111_run32 := by decide +kernel

private theorem box27686_25_gram1111_run : box27686_25_gram1110_left.bind (run row27686Orientation.signs 43 0x61a5a621321061a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a521737032a6212130321061a5a273a62121303210a2732173615221303210527321732130321021737653a3715371) = box27686_25_gram1111_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a621321061a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a521737032a6212130321061a5a273a62121303210a2732173615221303210527321732130321021737653a3715371 box27686_25_gram1111_run0_eq (box27686_25_gram1111_run32_eq)

private def box27686_25_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1111_run32 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1111_left : Option (Grid 12) := box27686_25_gram1111_leftRows.map Grid.ofRows
private theorem box27686_25_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1111_run32 0 0 1 7 (-38475957199676) false = box27686_25_gram1111_left := by decide +kernel

private def box27686_25_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1111_run32 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1111_right : Option (Grid 12) := box27686_25_gram1111_rightRows.map Grid.ofRows
private theorem box27686_25_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1111_run32 0 0 1 7 (-38475957199676) true = box27686_25_gram1111_right := by decide +kernel

private def box27686_25_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1111_left.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073843287a154715371817387a196719731914075a384938273817387a1537142314031632161a5817391434371a62143a787a3a27387a175a1a471a37170317621))).map Grid.toRows)
private def box27686_25_gram1112_run0 : Option (Grid 12) := box27686_25_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1112_run0_eq : (box27686_25_gram1111_left.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073843287a154715371817387a196719731914075a384938273817387a1537142314031632161a5817391434371a62143a787a3a27387a175a1a471a37170317621)) = box27686_25_gram1112_run0 := by decide +kernel

private def box27686_25_gram1112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1112_run0.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073))).map Grid.toRows)
private def box27686_25_gram1112_run32 : Option (Grid 12) := box27686_25_gram1112_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1112_run32_eq : (box27686_25_gram1112_run0.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073)) = box27686_25_gram1112_run32 := by decide +kernel

private def box27686_25_gram1112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1112_run32.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b682738173))).map Grid.toRows)
private def box27686_25_gram1112_run64 : Option (Grid 12) := box27686_25_gram1112_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1112_run64_eq : (box27686_25_gram1112_run32.bind (run row27686Orientation.signs 32 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b682738173)) = box27686_25_gram1112_run64 := by decide +kernel

private def box27686_25_gram1112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1112_run64.bind (run row27686Orientation.signs 2 0x21656174))).map Grid.toRows)
private def box27686_25_gram1112_run96 : Option (Grid 12) := box27686_25_gram1112_run96Rows.map Grid.ofRows
private theorem box27686_25_gram1112_run96_eq : (box27686_25_gram1112_run64.bind (run row27686Orientation.signs 2 0x21656174)) = box27686_25_gram1112_run96 := by decide +kernel

private theorem box27686_25_gram1112_run : box27686_25_gram1111_left.bind (run row27686Orientation.signs 98 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073843287a154715371817387a196719731914075a384938273817387a1537142314031632161a5817391434371a62143a787a3a27387a175a1a471a37170317621) = box27686_25_gram1112_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073843287a154715371817387a196719731914075a384938273817387a1537142314031632161a5817391434371a62143a787a3a27387a175a1a471a37170317621 box27686_25_gram1112_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073 box27686_25_gram1112_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b682738173 box27686_25_gram1112_run64_eq (box27686_25_gram1112_run96_eq)))

def box27686_25_gram1112 : Tree 12 := .close 98 0x2165617452a36493a27376536453a38276326432826186b963b996b8b39898b6817387a18621984086b996b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b898b6827381738073843287a18621984096b8827381738073843287a1862198408493827381738073843287a19840827381738073843287a154715371817387a196719731914075a384938273817387a1537142314031632161a5817391434371a62143a787a3a27387a175a1a471a37170317621
private theorem box27686_25_gram1112_checked : box27686_25_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1111_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1112_run (by decide +kernel)

private def box27686_25_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1111_right.bind (run row27686Orientation.signs 32 0x61a5817387a15371a621817387a175a13210a273817387a1a37181732173713276212130321087a375a32173a37153714371713287a1213032102173213032102173))).map Grid.toRows)
private def box27686_25_gram1113_run0 : Option (Grid 12) := box27686_25_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1113_run0_eq : (box27686_25_gram1111_right.bind (run row27686Orientation.signs 32 0x61a5817387a15371a621817387a175a13210a273817387a1a37181732173713276212130321087a375a32173a37153714371713287a1213032102173213032102173)) = box27686_25_gram1113_run0 := by decide +kernel

private def box27686_25_gram1113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1113_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_25_gram1113_run32 : Option (Grid 12) := box27686_25_gram1113_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1113_run32_eq : (box27686_25_gram1113_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_25_gram1113_run32 := by decide +kernel

private theorem box27686_25_gram1113_run : box27686_25_gram1111_right.bind (run row27686Orientation.signs 33 0x61a5817387a15371a621817387a175a13210a273817387a1a37181732173713276212130321087a375a32173a37153714371713287a1213032102173213032102173) = box27686_25_gram1113_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5817387a15371a621817387a175a13210a273817387a1a37181732173713276212130321087a375a32173a37153714371713287a1213032102173213032102173 box27686_25_gram1113_run0_eq (box27686_25_gram1113_run32_eq)

private def box27686_25_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1113_run32 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1113_left : Option (Grid 12) := box27686_25_gram1113_leftRows.map Grid.ofRows
private theorem box27686_25_gram1113_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1113_run32 0 0 1 10 (106521794291261) false = box27686_25_gram1113_left := by decide +kernel

private def box27686_25_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1113_run32 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1113_right : Option (Grid 12) := box27686_25_gram1113_rightRows.map Grid.ofRows
private theorem box27686_25_gram1113_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1113_run32 0 0 1 10 (106521794291261) true = box27686_25_gram1113_right := by decide +kernel

private def box27686_25_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1113_left.bind (run row27686Orientation.signs 24 0x5162613263b8b3a6ba86a681a6218621632163a886a561a5617582a38573a27382735273817387a185a175a1a621a321))).map Grid.toRows)
private def box27686_25_gram1114_run0 : Option (Grid 12) := box27686_25_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1114_run0_eq : (box27686_25_gram1113_left.bind (run row27686Orientation.signs 24 0x5162613263b8b3a6ba86a681a6218621632163a886a561a5617582a38573a27382735273817387a185a175a1a621a321)) = box27686_25_gram1114_run0 := by decide +kernel

private theorem box27686_25_gram1114_run : box27686_25_gram1113_left.bind (run row27686Orientation.signs 24 0x5162613263b8b3a6ba86a681a6218621632163a886a561a5617582a38573a27382735273817387a185a175a1a621a321) = box27686_25_gram1114_run0 :=
  box27686_25_gram1114_run0_eq

def box27686_25_gram1114 : Tree 12 := .close 24 0x5162613263b8b3a6ba86a681a6218621632163a886a561a5617582a38573a27382735273817387a185a175a1a621a321
private theorem box27686_25_gram1114_checked : box27686_25_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1113_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1114_run (by decide +kernel)

private def box27686_25_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1113_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b7948621632198409640b58664a561a582a3b78384a26072803287a1857184716471537142314031a6218621a321602143a7617587a382a3a2738273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram1115_run0 : Option (Grid 12) := box27686_25_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1115_run0_eq : (box27686_25_gram1113_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b7948621632198409640b58664a561a582a3b78384a26072803287a1857184716471537142314031a6218621a321602143a7617587a382a3a2738273817387a175a154a1a471a371)) = box27686_25_gram1115_run0 := by decide +kernel

private def box27686_25_gram1115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1115_run0.bind (run row27686Orientation.signs 10 0x63b996b898b6b3a6ba86b375b794862163219840))).map Grid.toRows)
private def box27686_25_gram1115_run32 : Option (Grid 12) := box27686_25_gram1115_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1115_run32_eq : (box27686_25_gram1115_run0.bind (run row27686Orientation.signs 10 0x63b996b898b6b3a6ba86b375b794862163219840)) = box27686_25_gram1115_run32 := by decide +kernel

private theorem box27686_25_gram1115_run : box27686_25_gram1113_right.bind (run row27686Orientation.signs 42 0x63b996b898b6b3a6ba86b375b7948621632198409640b58664a561a582a3b78384a26072803287a1857184716471537142314031a6218621a321602143a7617587a382a3a2738273817387a175a154a1a471a371) = box27686_25_gram1115_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b898b6b3a6ba86b375b7948621632198409640b58664a561a582a3b78384a26072803287a1857184716471537142314031a6218621a321602143a7617587a382a3a2738273817387a175a154a1a471a371 box27686_25_gram1115_run0_eq (box27686_25_gram1115_run32_eq)

def box27686_25_gram1115 : Tree 12 := .close 42 0x63b996b898b6b3a6ba86b375b7948621632198409640b58664a561a582a3b78384a26072803287a1857184716471537142314031a6218621a321602143a7617587a382a3a2738273817387a175a154a1a471a371
private theorem box27686_25_gram1115_checked : box27686_25_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1113_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1115_run (by decide +kernel)

def box27686_25_gram1113 : Tree 12 := .split 33 0x61a5817387a15371a621817387a175a13210a273817387a1a37181732173713276212130321087a375a32173a37153714371713287a1213032102173213032102173 1 10 (106521794291261) box27686_25_gram1114 box27686_25_gram1115
private theorem box27686_25_gram1113_checked : box27686_25_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1111_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1113_run box27686_25_gram1113_left_eq box27686_25_gram1113_right_eq box27686_25_gram1114_checked box27686_25_gram1115_checked

def box27686_25_gram1111 : Tree 12 := .split 43 0x61a5a621321061a5a273a6212130321061a5a2732173a6212130321061a5a273a6212130321061a521737032a6212130321061a5a273a62121303210a2732173615221303210527321732130321021737653a3715371 1 7 (-38475957199676) box27686_25_gram1112 box27686_25_gram1113
private theorem box27686_25_gram1111_checked : box27686_25_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1110_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1111_run box27686_25_gram1111_left_eq box27686_25_gram1111_right_eq box27686_25_gram1112_checked box27686_25_gram1113_checked

private def box27686_25_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1110_right.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021732130))).map Grid.toRows)
private def box27686_25_gram1116_run0 : Option (Grid 12) := box27686_25_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1116_run0_eq : (box27686_25_gram1110_right.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021732130)) = box27686_25_gram1116_run0 := by decide +kernel

private theorem box27686_25_gram1116_run : box27686_25_gram1110_right.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021732130) = box27686_25_gram1116_run0 :=
  box27686_25_gram1116_run0_eq

private def box27686_25_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1116_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1116_left : Option (Grid 12) := box27686_25_gram1116_leftRows.map Grid.ofRows
private theorem box27686_25_gram1116_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1116_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1116_left := by decide +kernel

private def box27686_25_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1116_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1116_right : Option (Grid 12) := box27686_25_gram1116_rightRows.map Grid.ofRows
private theorem box27686_25_gram1116_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1116_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1116_right := by decide +kernel

private def box27686_25_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1116_left.bind (run row27686Orientation.signs 32 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19731a621914061a5817387a1423140318173a65376539143635287a1437143a787a3a273527375a1a471a37153717031))).map Grid.toRows)
private def box27686_25_gram1117_run0 : Option (Grid 12) := box27686_25_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1117_run0_eq : (box27686_25_gram1116_left.bind (run row27686Orientation.signs 32 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19731a621914061a5817387a1423140318173a65376539143635287a1437143a787a3a273527375a1a471a37153717031)) = box27686_25_gram1117_run0 := by decide +kernel

private def box27686_25_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1117_run0.bind (run row27686Orientation.signs 32 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1))).map Grid.toRows)
private def box27686_25_gram1117_run32 : Option (Grid 12) := box27686_25_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1117_run32_eq : (box27686_25_gram1117_run0.bind (run row27686Orientation.signs 32 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1)) = box27686_25_gram1117_run32 := by decide +kernel

private def box27686_25_gram1117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1117_run32.bind (run row27686Orientation.signs 4 0x61a5849381738073))).map Grid.toRows)
private def box27686_25_gram1117_run64 : Option (Grid 12) := box27686_25_gram1117_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1117_run64_eq : (box27686_25_gram1117_run32.bind (run row27686Orientation.signs 4 0x61a5849381738073)) = box27686_25_gram1117_run64 := by decide +kernel

private theorem box27686_25_gram1117_run : box27686_25_gram1116_left.bind (run row27686Orientation.signs 68 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19731a621914061a5817387a1423140318173a65376539143635287a1437143a787a3a273527375a1a471a37153717031) = box27686_25_gram1117_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19731a621914061a5817387a1423140318173a65376539143635287a1437143a787a3a273527375a1a471a37153717031 box27686_25_gram1117_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1 box27686_25_gram1117_run32_eq (box27686_25_gram1117_run64_eq))

private def box27686_25_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1117_run64 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1117_left : Option (Grid 12) := box27686_25_gram1117_leftRows.map Grid.ofRows
private theorem box27686_25_gram1117_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1117_run64 0 0 1 10 (106521794291261) false = box27686_25_gram1117_left := by decide +kernel

private def box27686_25_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1117_run64 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1117_right : Option (Grid 12) := box27686_25_gram1117_rightRows.map Grid.ofRows
private theorem box27686_25_gram1117_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1117_run64 0 0 1 10 (106521794291261) true = box27686_25_gram1117_right := by decide +kernel

private def box27686_25_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1117_left.bind (run row27686Orientation.signs 32 0x218661a5216582738173618287a18261a62186b996b861a582735273817387a196715371a621862176219840617584939783a27382738173807387a175a184a1a471a37176219840))).map Grid.toRows)
private def box27686_25_gram1118_run0 : Option (Grid 12) := box27686_25_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1118_run0_eq : (box27686_25_gram1117_left.bind (run row27686Orientation.signs 32 0x218661a5216582738173618287a18261a62186b996b861a582735273817387a196715371a621862176219840617584939783a27382738173807387a175a184a1a471a37176219840)) = box27686_25_gram1118_run0 := by decide +kernel

private def box27686_25_gram1118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1118_run0.bind (run row27686Orientation.signs 4 0x218661a521658273))).map Grid.toRows)
private def box27686_25_gram1118_run32 : Option (Grid 12) := box27686_25_gram1118_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1118_run32_eq : (box27686_25_gram1118_run0.bind (run row27686Orientation.signs 4 0x218661a521658273)) = box27686_25_gram1118_run32 := by decide +kernel

private theorem box27686_25_gram1118_run : box27686_25_gram1117_left.bind (run row27686Orientation.signs 36 0x218661a5216582738173618287a18261a62186b996b861a582735273817387a196715371a621862176219840617584939783a27382738173807387a175a184a1a471a37176219840) = box27686_25_gram1118_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x218661a5216582738173618287a18261a62186b996b861a582735273817387a196715371a621862176219840617584939783a27382738173807387a175a184a1a471a37176219840 box27686_25_gram1118_run0_eq (box27686_25_gram1118_run32_eq)

def box27686_25_gram1118 : Tree 12 := .close 36 0x218661a5216582738173618287a18261a62186b996b861a582735273817387a196715371a621862176219840617584939783a27382738173807387a175a184a1a471a37176219840
private theorem box27686_25_gram1118_checked : box27686_25_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1117_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1118_run (by decide +kernel)

private def box27686_25_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1117_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671984086b996b8617563529671847186217621984061758493827352738173807387a175a184a1a47176219840))).map Grid.toRows)
private def box27686_25_gram1119_run0 : Option (Grid 12) := box27686_25_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1119_run0_eq : (box27686_25_gram1117_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671984086b996b8617563529671847186217621984061758493827352738173807387a175a184a1a47176219840)) = box27686_25_gram1119_run0 := by decide +kernel

private theorem box27686_25_gram1119_run : box27686_25_gram1117_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69671984086b996b8617563529671847186217621984061758493827352738173807387a175a184a1a47176219840) = box27686_25_gram1119_run0 :=
  box27686_25_gram1119_run0_eq

def box27686_25_gram1119 : Tree 12 := .close 27 0x63b996b8b39898b69671984086b996b8617563529671847186217621984061758493827352738173807387a175a184a1a47176219840
private theorem box27686_25_gram1119_checked : box27686_25_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1117_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1119_run (by decide +kernel)

def box27686_25_gram1117 : Tree 12 := .split 68 0x61a5849381738073843287a1a621984061a58493827381738073843287a1a62161a58273817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19731a621914061a5817387a1423140318173a65376539143635287a1437143a787a3a273527375a1a471a37153717031 1 10 (106521794291261) box27686_25_gram1118 box27686_25_gram1119
private theorem box27686_25_gram1117_checked : box27686_25_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1116_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1117_run box27686_25_gram1117_left_eq box27686_25_gram1117_right_eq box27686_25_gram1118_checked box27686_25_gram1119_checked

private def box27686_25_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1116_right.bind (run row27686Orientation.signs 32 0x817387a18173217387a176212130321061a5817387a1a62121303210817387a181732173703287a1817387a1a2738173615240312130321043a787a35273217387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1120_run0 : Option (Grid 12) := box27686_25_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1120_run0_eq : (box27686_25_gram1116_right.bind (run row27686Orientation.signs 32 0x817387a18173217387a176212130321061a5817387a1a62121303210817387a181732173703287a1817387a1a2738173615240312130321043a787a35273217387a175a1a471a371537143717031)) = box27686_25_gram1120_run0 := by decide +kernel

private def box27686_25_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1120_run0.bind (run row27686Orientation.signs 7 0x817387a18173217387a176212130))).map Grid.toRows)
private def box27686_25_gram1120_run32 : Option (Grid 12) := box27686_25_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1120_run32_eq : (box27686_25_gram1120_run0.bind (run row27686Orientation.signs 7 0x817387a18173217387a176212130)) = box27686_25_gram1120_run32 := by decide +kernel

private theorem box27686_25_gram1120_run : box27686_25_gram1116_right.bind (run row27686Orientation.signs 39 0x817387a18173217387a176212130321061a5817387a1a62121303210817387a181732173703287a1817387a1a2738173615240312130321043a787a35273217387a175a1a471a371537143717031) = box27686_25_gram1120_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817387a18173217387a176212130321061a5817387a1a62121303210817387a181732173703287a1817387a1a2738173615240312130321043a787a35273217387a175a1a471a371537143717031 box27686_25_gram1120_run0_eq (box27686_25_gram1120_run32_eq)

private def box27686_25_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1120_run32 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1120_left : Option (Grid 12) := box27686_25_gram1120_leftRows.map Grid.ofRows
private theorem box27686_25_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1120_run32 0 0 1 10 (106521794291261) false = box27686_25_gram1120_left := by decide +kernel

private def box27686_25_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1120_run32 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1120_right : Option (Grid 12) := box27686_25_gram1120_rightRows.map Grid.ofRows
private theorem box27686_25_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1120_run32 0 0 1 10 (106521794291261) true = box27686_25_gram1120_right := by decide +kernel

private def box27686_25_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1120_left.bind (run row27686Orientation.signs 27 0x86b996b898b6867176219840964096b864a561a58173807387a184a1a681867164715471a6216021984084a761758173807387a175a1))).map Grid.toRows)
private def box27686_25_gram1121_run0 : Option (Grid 12) := box27686_25_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1121_run0_eq : (box27686_25_gram1120_left.bind (run row27686Orientation.signs 27 0x86b996b898b6867176219840964096b864a561a58173807387a184a1a681867164715471a6216021984084a761758173807387a175a1)) = box27686_25_gram1121_run0 := by decide +kernel

private theorem box27686_25_gram1121_run : box27686_25_gram1120_left.bind (run row27686Orientation.signs 27 0x86b996b898b6867176219840964096b864a561a58173807387a184a1a681867164715471a6216021984084a761758173807387a175a1) = box27686_25_gram1121_run0 :=
  box27686_25_gram1121_run0_eq

def box27686_25_gram1121 : Tree 12 := .close 27 0x86b996b898b6867176219840964096b864a561a58173807387a184a1a681867164715471a6216021984084a761758173807387a175a1
private theorem box27686_25_gram1121_checked : box27686_25_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1121_run (by decide +kernel)

private def box27686_25_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1120_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b7838173807387a1a6818671854198409640b58664a58173807387a184a18671857164715471637153714031a6217621602184a743a76175a273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram1122_run0 : Option (Grid 12) := box27686_25_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1122_run0_eq : (box27686_25_gram1120_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b7838173807387a1a6818671854198409640b58664a58173807387a184a18671857164715471637153714031a6217621602184a743a76175a273817387a175a154a1a471a371)) = box27686_25_gram1122_run0 := by decide +kernel

private def box27686_25_gram1122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1122_run0.bind (run row27686Orientation.signs 21 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b78381738073))).map Grid.toRows)
private def box27686_25_gram1122_run32 : Option (Grid 12) := box27686_25_gram1122_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1122_run32_eq : (box27686_25_gram1122_run0.bind (run row27686Orientation.signs 21 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b78381738073)) = box27686_25_gram1122_run32 := by decide +kernel

private theorem box27686_25_gram1122_run : box27686_25_gram1120_right.bind (run row27686Orientation.signs 53 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b7838173807387a1a6818671854198409640b58664a58173807387a184a18671857164715471637153714031a6217621602184a743a76175a273817387a175a154a1a471a371) = box27686_25_gram1122_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b7838173807387a1a6818671854198409640b58664a58173807387a184a18671857164715471637153714031a6217621602184a743a76175a273817387a175a154a1a471a371 box27686_25_gram1122_run0_eq (box27686_25_gram1122_run32_eq)

def box27686_25_gram1122 : Tree 12 := .close 53 0x63b996b898b6b3a6ba86b375b783a68186719840964086b963b996b898b6b58664a5b375b7838173807387a1a6818671854198409640b58664a58173807387a184a18671857164715471637153714031a6217621602184a743a76175a273817387a175a154a1a471a371
private theorem box27686_25_gram1122_checked : box27686_25_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1120_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1122_run (by decide +kernel)

def box27686_25_gram1120 : Tree 12 := .split 39 0x817387a18173217387a176212130321061a5817387a1a62121303210817387a181732173703287a1817387a1a2738173615240312130321043a787a35273217387a175a1a471a371537143717031 1 10 (106521794291261) box27686_25_gram1121 box27686_25_gram1122
private theorem box27686_25_gram1120_checked : box27686_25_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1116_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1120_run box27686_25_gram1120_left_eq box27686_25_gram1120_right_eq box27686_25_gram1121_checked box27686_25_gram1122_checked

def box27686_25_gram1116 : Tree 12 := .split 10 0x2130321021732130321021732130321021732130 1 7 (-38475957199676) box27686_25_gram1117 box27686_25_gram1120
private theorem box27686_25_gram1116_checked : box27686_25_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1110_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1116_run box27686_25_gram1116_left_eq box27686_25_gram1116_right_eq box27686_25_gram1117_checked box27686_25_gram1120_checked

def box27686_25_gram1110 : Tree 12 := .split 3 0x637275a13210 3 7 (31491043460220) box27686_25_gram1111 box27686_25_gram1116
theorem box27686_25_gram1110_checked : box27686_25_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1102_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1110_run box27686_25_gram1110_left_eq box27686_25_gram1110_right_eq box27686_25_gram1111_checked box27686_25_gram1116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
