module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram571_right.bind (run row27686Orientation.signs 7 0x9230437195414375a47154717031))).map Grid.toRows)
private def box27686_4_gram589_run0 : Option (Grid 12) := box27686_4_gram589_run0Rows.map Grid.ofRows
private theorem box27686_4_gram589_run0_eq : (box27686_4_gram571_right.bind (run row27686Orientation.signs 7 0x9230437195414375a47154717031)) = box27686_4_gram589_run0 := by decide +kernel

private theorem box27686_4_gram589_run : box27686_4_gram571_right.bind (run row27686Orientation.signs 7 0x9230437195414375a47154717031) = box27686_4_gram589_run0 :=
  box27686_4_gram589_run0_eq

private def box27686_4_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram589_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram589_left : Option (Grid 12) := box27686_4_gram589_leftRows.map Grid.ofRows
private theorem box27686_4_gram589_left_eq : splitChild? row27686Orientation.signs box27686_4_gram589_run0 0 0 1 10 (133852244287610) false = box27686_4_gram589_left := by decide +kernel

private def box27686_4_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram589_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram589_right : Option (Grid 12) := box27686_4_gram589_rightRows.map Grid.ofRows
private theorem box27686_4_gram589_right_eq : splitChild? row27686Orientation.signs box27686_4_gram589_run0 0 0 1 10 (133852244287610) true = box27686_4_gram589_right := by decide +kernel

private def box27686_4_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram589_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941))).map Grid.toRows)
private def box27686_4_gram590_run0 : Option (Grid 12) := box27686_4_gram590_run0Rows.map Grid.ofRows
private theorem box27686_4_gram590_run0_eq : (box27686_4_gram589_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941)) = box27686_4_gram590_run0 := by decide +kernel

private theorem box27686_4_gram590_run : box27686_4_gram589_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941) = box27686_4_gram590_run0 :=
  box27686_4_gram590_run0_eq

private def box27686_4_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram590_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram590_left : Option (Grid 12) := box27686_4_gram590_leftRows.map Grid.ofRows
private theorem box27686_4_gram590_left_eq : splitChild? row27686Orientation.signs box27686_4_gram590_run0 0 0 3 7 (23158956529644) false = box27686_4_gram590_left := by decide +kernel

private def box27686_4_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram590_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram590_right : Option (Grid 12) := box27686_4_gram590_rightRows.map Grid.ofRows
private theorem box27686_4_gram590_right_eq : splitChild? row27686Orientation.signs box27686_4_gram590_run0 0 0 3 7 (23158956529644) true = box27686_4_gram590_right := by decide +kernel

private def box27686_4_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram590_left.bind (run row27686Orientation.signs 14 0x213032102173321091402130321021734031213087a3a37143713270))).map Grid.toRows)
private def box27686_4_gram591_run0 : Option (Grid 12) := box27686_4_gram591_run0Rows.map Grid.ofRows
private theorem box27686_4_gram591_run0_eq : (box27686_4_gram590_left.bind (run row27686Orientation.signs 14 0x213032102173321091402130321021734031213087a3a37143713270)) = box27686_4_gram591_run0 := by decide +kernel

private theorem box27686_4_gram591_run : box27686_4_gram590_left.bind (run row27686Orientation.signs 14 0x213032102173321091402130321021734031213087a3a37143713270) = box27686_4_gram591_run0 :=
  box27686_4_gram591_run0_eq

private def box27686_4_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram591_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram591_left : Option (Grid 12) := box27686_4_gram591_leftRows.map Grid.ofRows
private theorem box27686_4_gram591_left_eq : splitChild? row27686Orientation.signs box27686_4_gram591_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram591_left := by decide +kernel

private def box27686_4_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram591_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram591_right : Option (Grid 12) := box27686_4_gram591_rightRows.map Grid.ofRows
private theorem box27686_4_gram591_right_eq : splitChild? row27686Orientation.signs box27686_4_gram591_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram591_right := by decide +kernel

private def box27686_4_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram591_left.bind (run row27686Orientation.signs 32 0xa094a084a983a073807387a180918471a387917487a39783917381738741a341a49087a38493a983978381738471a3414031a940981087a38473a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram592_run0 : Option (Grid 12) := box27686_4_gram592_run0Rows.map Grid.ofRows
private theorem box27686_4_gram592_run0_eq : (box27686_4_gram591_left.bind (run row27686Orientation.signs 32 0xa094a084a983a073807387a180918471a387917487a39783917381738741a341a49087a38493a983978381738471a3414031a940981087a38473a0738073914387a1a471a37143717031)) = box27686_4_gram592_run0 := by decide +kernel

private def box27686_4_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram592_run0.bind (run row27686Orientation.signs 5 0xa094a084a983a0738073))).map Grid.toRows)
private def box27686_4_gram592_run32 : Option (Grid 12) := box27686_4_gram592_run32Rows.map Grid.ofRows
private theorem box27686_4_gram592_run32_eq : (box27686_4_gram592_run0.bind (run row27686Orientation.signs 5 0xa094a084a983a0738073)) = box27686_4_gram592_run32 := by decide +kernel

private theorem box27686_4_gram592_run : box27686_4_gram591_left.bind (run row27686Orientation.signs 37 0xa094a084a983a073807387a180918471a387917487a39783917381738741a341a49087a38493a983978381738471a3414031a940981087a38473a0738073914387a1a471a37143717031) = box27686_4_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa094a084a983a073807387a180918471a387917487a39783917381738741a341a49087a38493a983978381738471a3414031a940981087a38473a0738073914387a1a471a37143717031 box27686_4_gram592_run0_eq (box27686_4_gram592_run32_eq)

def box27686_4_gram592 : Tree 12 := .close 37 0xa094a084a983a073807387a180918471a387917487a39783917381738741a341a49087a38493a983978381738471a3414031a940981087a38473a0738073914387a1a471a37143717031
private theorem box27686_4_gram592_checked : box27686_4_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram592_run (by decide +kernel)

private def box27686_4_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram591_right.bind (run row27686Orientation.signs 32 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a9839783a27382735273817321738073a65363529871973150314031a94021306320321087a352732173a07350739143607275a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_4_gram593_run0 : Option (Grid 12) := box27686_4_gram593_run0Rows.map Grid.ofRows
private theorem box27686_4_gram593_run0_eq : (box27686_4_gram591_right.bind (run row27686Orientation.signs 32 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a9839783a27382735273817321738073a65363529871973150314031a94021306320321087a352732173a07350739143607275a1a471a37153714371703121303210)) = box27686_4_gram593_run0 := by decide +kernel

private def box27686_4_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram593_run0.bind (run row27686Orientation.signs 28 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a983))).map Grid.toRows)
private def box27686_4_gram593_run32 : Option (Grid 12) := box27686_4_gram593_run32Rows.map Grid.ofRows
private theorem box27686_4_gram593_run32_eq : (box27686_4_gram593_run0.bind (run row27686Orientation.signs 28 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a983)) = box27686_4_gram593_run32 := by decide +kernel

private theorem box27686_4_gram593_run : box27686_4_gram591_right.bind (run row27686Orientation.signs 60 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a9839783a27382735273817321738073a65363529871973150314031a94021306320321087a352732173a07350739143607275a1a471a37153714371703121303210) = box27686_4_gram593_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a9839783a27382735273817321738073a65363529871973150314031a94021306320321087a352732173a07350739143607275a1a471a37153714371703121303210 box27686_4_gram593_run0_eq (box27686_4_gram593_run32_eq)

def box27686_4_gram593 : Tree 12 := .close 60 0x7691967197619731762121309610321096b861a591749783987321737692605296a19741a6218621914021309810321061a5917492a3a9839783a27382735273817321738073a65363529871973150314031a94021306320321087a352732173a07350739143607275a1a471a37153714371703121303210
private theorem box27686_4_gram593_checked : box27686_4_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram593_run (by decide +kernel)

def box27686_4_gram591 : Tree 12 := .split 14 0x213032102173321091402130321021734031213087a3a37143713270 1 7 (-74802887105749) box27686_4_gram592 box27686_4_gram593
private theorem box27686_4_gram591_checked : box27686_4_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram590_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram591_run box27686_4_gram591_left_eq box27686_4_gram591_right_eq box27686_4_gram592_checked box27686_4_gram593_checked

private def box27686_4_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram590_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_4_gram594_run0 : Option (Grid 12) := box27686_4_gram594_run0Rows.map Grid.ofRows
private theorem box27686_4_gram594_run0_eq : (box27686_4_gram590_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_4_gram594_run0 := by decide +kernel

private theorem box27686_4_gram594_run : box27686_4_gram590_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_4_gram594_run0 :=
  box27686_4_gram594_run0_eq

private def box27686_4_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram594_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram594_left : Option (Grid 12) := box27686_4_gram594_leftRows.map Grid.ofRows
private theorem box27686_4_gram594_left_eq : splitChild? row27686Orientation.signs box27686_4_gram594_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram594_left := by decide +kernel

private def box27686_4_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram594_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram594_right : Option (Grid 12) := box27686_4_gram594_rightRows.map Grid.ofRows
private theorem box27686_4_gram594_right_eq : splitChild? row27686Orientation.signs box27686_4_gram594_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram594_right := by decide +kernel

private def box27686_4_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram594_left.bind (run row27686Orientation.signs 22 0xa08480738091a09491748493a98397838471a3414031981087a38473a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram595_run0 : Option (Grid 12) := box27686_4_gram595_run0Rows.map Grid.ofRows
private theorem box27686_4_gram595_run0_eq : (box27686_4_gram594_left.bind (run row27686Orientation.signs 22 0xa08480738091a09491748493a98397838471a3414031981087a38473a0738073914387a1a471a37143717031)) = box27686_4_gram595_run0 := by decide +kernel

private theorem box27686_4_gram595_run : box27686_4_gram594_left.bind (run row27686Orientation.signs 22 0xa08480738091a09491748493a98397838471a3414031981087a38473a0738073914387a1a471a37143717031) = box27686_4_gram595_run0 :=
  box27686_4_gram595_run0_eq

def box27686_4_gram595 : Tree 12 := .close 22 0xa08480738091a09491748493a98397838471a3414031981087a38473a0738073914387a1a471a37143717031
private theorem box27686_4_gram595_checked : box27686_4_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram594_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram595_run (by decide +kernel)

private def box27686_4_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram594_right.bind (run row27686Orientation.signs 32 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073a65363528471874184a091409810321087a38493527381732173a073807363729871a341973150314031327087a35073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram596_run0 : Option (Grid 12) := box27686_4_gram596_run0Rows.map Grid.ofRows
private theorem box27686_4_gram596_run0_eq : (box27686_4_gram594_right.bind (run row27686Orientation.signs 32 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073a65363528471874184a091409810321087a38493527381732173a073807363729871a341973150314031327087a35073914387a175a1a471a371537143717031)) = box27686_4_gram596_run0 := by decide +kernel

private def box27686_4_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram596_run0.bind (run row27686Orientation.signs 32 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073))).map Grid.toRows)
private def box27686_4_gram596_run32 : Option (Grid 12) := box27686_4_gram596_run32Rows.map Grid.ofRows
private theorem box27686_4_gram596_run32_eq : (box27686_4_gram596_run0.bind (run row27686Orientation.signs 32 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073)) = box27686_4_gram596_run32 := by decide +kernel

private def box27686_4_gram596_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram596_run32.bind (run row27686Orientation.signs 2 0x76517621))).map Grid.toRows)
private def box27686_4_gram596_run64 : Option (Grid 12) := box27686_4_gram596_run64Rows.map Grid.ofRows
private theorem box27686_4_gram596_run64_eq : (box27686_4_gram596_run32.bind (run row27686Orientation.signs 2 0x76517621)) = box27686_4_gram596_run64 := by decide +kernel

private theorem box27686_4_gram596_run : box27686_4_gram594_right.bind (run row27686Orientation.signs 66 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073a65363528471874184a091409810321087a38493527381732173a073807363729871a341973150314031327087a35073914387a175a1a471a371537143717031) = box27686_4_gram596_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073a65363528471874184a091409810321087a38493527381732173a073807363729871a341973150314031327087a35073914387a175a1a471a371537143717031 box27686_4_gram596_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073 box27686_4_gram596_run32_eq (box27686_4_gram596_run64_eq))

def box27686_4_gram596 : Tree 12 := .close 66 0x765176216190762061a960a996b861a5a6859174a9839783908385732173605287a1809185718741a6218621a9409840321061a591749783a27382735273817321738073a65363528471874184a091409810321087a38493527381732173a073807363729871a341973150314031327087a35073914387a175a1a471a371537143717031
private theorem box27686_4_gram596_checked : box27686_4_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram594_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram596_run (by decide +kernel)

def box27686_4_gram594 : Tree 12 := .split 2 0x87a3a371 1 7 (-74802887105749) box27686_4_gram595 box27686_4_gram596
private theorem box27686_4_gram594_checked : box27686_4_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram590_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram594_run box27686_4_gram594_left_eq box27686_4_gram594_right_eq box27686_4_gram595_checked box27686_4_gram596_checked

def box27686_4_gram590 : Tree 12 := .split 4 0xa34175a1a471a941 3 7 (23158956529644) box27686_4_gram591 box27686_4_gram594
private theorem box27686_4_gram590_checked : box27686_4_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram590_run box27686_4_gram590_left_eq box27686_4_gram590_right_eq box27686_4_gram591_checked box27686_4_gram594_checked

private def box27686_4_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram589_right.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_4_gram597_run0 : Option (Grid 12) := box27686_4_gram597_run0Rows.map Grid.ofRows
private theorem box27686_4_gram597_run0_eq : (box27686_4_gram589_right.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_4_gram597_run0 := by decide +kernel

private theorem box27686_4_gram597_run : box27686_4_gram589_right.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_4_gram597_run0 :=
  box27686_4_gram597_run0_eq

private def box27686_4_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram597_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram597_left : Option (Grid 12) := box27686_4_gram597_leftRows.map Grid.ofRows
private theorem box27686_4_gram597_left_eq : splitChild? row27686Orientation.signs box27686_4_gram597_run0 0 0 3 7 (23158956529644) false = box27686_4_gram597_left := by decide +kernel

private def box27686_4_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram597_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram597_right : Option (Grid 12) := box27686_4_gram597_rightRows.map Grid.ofRows
private theorem box27686_4_gram597_right_eq : splitChild? row27686Orientation.signs box27686_4_gram597_run0 0 0 3 7 (23158956529644) true = box27686_4_gram597_right := by decide +kernel

private def box27686_4_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram597_left.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021733270))).map Grid.toRows)
private def box27686_4_gram598_run0 : Option (Grid 12) := box27686_4_gram598_run0Rows.map Grid.ofRows
private theorem box27686_4_gram598_run0_eq : (box27686_4_gram597_left.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021733270)) = box27686_4_gram598_run0 := by decide +kernel

private theorem box27686_4_gram598_run : box27686_4_gram597_left.bind (run row27686Orientation.signs 10 0x2130321021732130321021732130321021733270) = box27686_4_gram598_run0 :=
  box27686_4_gram598_run0_eq

private def box27686_4_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram598_run0 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram598_left : Option (Grid 12) := box27686_4_gram598_leftRows.map Grid.ofRows
private theorem box27686_4_gram598_left_eq : splitChild? row27686Orientation.signs box27686_4_gram598_run0 0 0 1 7 (-74802887105749) false = box27686_4_gram598_left := by decide +kernel

private def box27686_4_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram598_run0 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram598_right : Option (Grid 12) := box27686_4_gram598_rightRows.map Grid.ofRows
private theorem box27686_4_gram598_right_eq : splitChild? row27686Orientation.signs box27686_4_gram598_run0 0 0 1 7 (-74802887105749) true = box27686_4_gram598_right := by decide +kernel

private def box27686_4_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram598_left.bind (run row27686Orientation.signs 32 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a58793849321738073a653635280919871a94097409140321087a3a27352732173a0736372a051a34197315031403132705073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram599_run0 : Option (Grid 12) := box27686_4_gram599_run0Rows.map Grid.ofRows
private theorem box27686_4_gram599_run0_eq : (box27686_4_gram598_left.bind (run row27686Orientation.signs 32 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a58793849321738073a653635280919871a94097409140321087a3a27352732173a0736372a051a34197315031403132705073914375a1a471a371537143717031)) = box27686_4_gram599_run0 := by decide +kernel

private def box27686_4_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram599_run0.bind (run row27686Orientation.signs 32 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a5))).map Grid.toRows)
private def box27686_4_gram599_run32 : Option (Grid 12) := box27686_4_gram599_run32Rows.map Grid.ofRows
private theorem box27686_4_gram599_run32_eq : (box27686_4_gram599_run0.bind (run row27686Orientation.signs 32 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a5)) = box27686_4_gram599_run32 := by decide +kernel

private def box27686_4_gram599_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram599_run32.bind (run row27686Orientation.signs 9 0x86a5a67575a3a693a9838573a38263728732))).map Grid.toRows)
private def box27686_4_gram599_run64 : Option (Grid 12) := box27686_4_gram599_run64Rows.map Grid.ofRows
private theorem box27686_4_gram599_run64_eq : (box27686_4_gram599_run32.bind (run row27686Orientation.signs 9 0x86a5a67575a3a693a9838573a38263728732)) = box27686_4_gram599_run64 := by decide +kernel

private theorem box27686_4_gram599_run : box27686_4_gram598_left.bind (run row27686Orientation.signs 73 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a58793849321738073a653635280919871a94097409140321087a3a27352732173a0736372a051a34197315031403132705073914375a1a471a371537143717031) = box27686_4_gram599_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a58793849321738073a653635280919871a94097409140321087a3a27352732173a0736372a051a34197315031403132705073914375a1a471a371537143717031 box27686_4_gram599_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a5 box27686_4_gram599_run32_eq (box27686_4_gram599_run64_eq))

def box27686_4_gram599 : Tree 12 := .close 73 0x86a5a67575a3a693a9838573a382637287327691768196718261321086b996b898b661a598739671a62186217621984061a58273217376a28471a621321084a761a58793a2732173a6219840321084a761a58793849321738073a653635280919871a94097409140321087a3a27352732173a0736372a051a34197315031403132705073914375a1a471a371537143717031
private theorem box27686_4_gram599_checked : box27686_4_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram599_run (by decide +kernel)

private def box27686_4_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram598_right.bind (run row27686Orientation.signs 32 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5a2732173807350739853a653765395436352857154715371a341503140312130321087a375a3527321739143637287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_4_gram600_run0 : Option (Grid 12) := box27686_4_gram600_run0Rows.map Grid.ofRows
private theorem box27686_4_gram600_run0_eq : (box27686_4_gram598_right.bind (run row27686Orientation.signs 32 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5a2732173807350739853a653765395436352857154715371a341503140312130321087a375a3527321739143637287a175a1a471a37153714371703121303210)) = box27686_4_gram600_run0 := by decide +kernel

private def box27686_4_gram600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram600_run0.bind (run row27686Orientation.signs 32 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5))).map Grid.toRows)
private def box27686_4_gram600_run32 : Option (Grid 12) := box27686_4_gram600_run32Rows.map Grid.ofRows
private theorem box27686_4_gram600_run32_eq : (box27686_4_gram600_run0.bind (run row27686Orientation.signs 32 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5)) = box27686_4_gram600_run32 := by decide +kernel

private def box27686_4_gram600_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram600_run32.bind (run row27686Orientation.signs 20 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021))).map Grid.toRows)
private def box27686_4_gram600_run64 : Option (Grid 12) := box27686_4_gram600_run64Rows.map Grid.ofRows
private theorem box27686_4_gram600_run64_eq : (box27686_4_gram600_run32.bind (run row27686Orientation.signs 20 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021)) = box27686_4_gram600_run64 := by decide +kernel

private theorem box27686_4_gram600_run : box27686_4_gram598_right.bind (run row27686Orientation.signs 84 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5a2732173807350739853a653765395436352857154715371a341503140312130321087a375a3527321739143637287a175a1a471a37153714371703121303210) = box27686_4_gram600_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5a2732173807350739853a653765395436352857154715371a341503140312130321087a375a3527321739143637287a175a1a471a37153714371703121303210 box27686_4_gram600_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5 box27686_4_gram600_run32_eq (box27686_4_gram600_run64_eq))

def box27686_4_gram600 : Tree 12 := .close 84 0x90616021916096b898b661a5609490a3a693a9832173a073a3829671647182618621762163216021a940321086b998b661a5a27382732173967182616451a051a6218621762198402130321061a58493a27382732173809197419731a62191402130321084a761a5a2732173807350739853a653765395436352857154715371a341503140312130321087a375a3527321739143637287a175a1a471a37153714371703121303210
private theorem box27686_4_gram600_checked : box27686_4_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram598_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram600_run (by decide +kernel)

def box27686_4_gram598 : Tree 12 := .split 10 0x2130321021732130321021732130321021733270 1 7 (-74802887105749) box27686_4_gram599 box27686_4_gram600
private theorem box27686_4_gram598_checked : box27686_4_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram598_run box27686_4_gram598_left_eq box27686_4_gram598_right_eq box27686_4_gram599_checked box27686_4_gram600_checked

private theorem box27686_4_gram601_run : box27686_4_gram597_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram597_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram597_right

private def box27686_4_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram597_right 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram601_left : Option (Grid 12) := box27686_4_gram601_leftRows.map Grid.ofRows
private theorem box27686_4_gram601_left_eq : splitChild? row27686Orientation.signs box27686_4_gram597_right 0 0 1 7 (-74802887105749) false = box27686_4_gram601_left := by decide +kernel

private def box27686_4_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram597_right 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram601_right : Option (Grid 12) := box27686_4_gram601_rightRows.map Grid.ofRows
private theorem box27686_4_gram601_right_eq : splitChild? row27686Orientation.signs box27686_4_gram597_right 0 0 1 7 (-74802887105749) true = box27686_4_gram601_right := by decide +kernel

private def box27686_4_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram601_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a5827376a2a62161a587939873a621984084a761a5879384938073a653635298719740914087a3a2735273217363725371a341973140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram602_run0 : Option (Grid 12) := box27686_4_gram602_run0Rows.map Grid.ofRows
private theorem box27686_4_gram602_run0_eq : (box27686_4_gram601_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a5827376a2a62161a587939873a621984084a761a5879384938073a653635298719740914087a3a2735273217363725371a341973140313270914375a1a471a37143717031)) = box27686_4_gram602_run0 := by decide +kernel

private def box27686_4_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram602_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718621762161a5827376a2))).map Grid.toRows)
private def box27686_4_gram602_run32 : Option (Grid 12) := box27686_4_gram602_run32Rows.map Grid.ofRows
private theorem box27686_4_gram602_run32_eq : (box27686_4_gram602_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718621762161a5827376a2)) = box27686_4_gram602_run32 := by decide +kernel

private theorem box27686_4_gram602_run : box27686_4_gram601_left.bind (run row27686Orientation.signs 41 0x86b996b898b696718621762161a5827376a2a62161a587939873a621984084a761a5879384938073a653635298719740914087a3a2735273217363725371a341973140313270914375a1a471a37143717031) = box27686_4_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696718621762161a5827376a2a62161a587939873a621984084a761a5879384938073a653635298719740914087a3a2735273217363725371a341973140313270914375a1a471a37143717031 box27686_4_gram602_run0_eq (box27686_4_gram602_run32_eq)

def box27686_4_gram602 : Tree 12 := .close 41 0x86b996b898b696718621762161a5827376a2a62161a587939873a621984084a761a5879384938073a653635298719740914087a3a2735273217363725371a341973140313270914375a1a471a37143717031
private theorem box27686_4_gram602_checked : box27686_4_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram602_run (by decide +kernel)

private def box27686_4_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram601_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a6536352809153719741973198409140321084a787a352732173a07380736372a3414031327087a3849398539543914387a175a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_4_gram603_run0 : Option (Grid 12) := box27686_4_gram603_run0Rows.map Grid.ofRows
private theorem box27686_4_gram603_run0_eq : (box27686_4_gram601_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a6536352809153719741973198409140321084a787a352732173a07380736372a3414031327087a3849398539543914387a175a18571a4715471a371537143717031)) = box27686_4_gram603_run0 := by decide +kernel

private def box27686_4_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram603_run0.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a653))).map Grid.toRows)
private def box27686_4_gram603_run32 : Option (Grid 12) := box27686_4_gram603_run32Rows.map Grid.ofRows
private theorem box27686_4_gram603_run32_eq : (box27686_4_gram603_run0.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a653)) = box27686_4_gram603_run32 := by decide +kernel

private def box27686_4_gram603_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram603_run32.bind (run row27686Orientation.signs 14 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732))).map Grid.toRows)
private def box27686_4_gram603_run64 : Option (Grid 12) := box27686_4_gram603_run64Rows.map Grid.ofRows
private theorem box27686_4_gram603_run64_eq : (box27686_4_gram603_run32.bind (run row27686Orientation.signs 14 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732)) = box27686_4_gram603_run64 := by decide +kernel

private theorem box27686_4_gram603_run : box27686_4_gram601_right.bind (run row27686Orientation.signs 78 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a6536352809153719741973198409140321084a787a352732173a07380736372a3414031327087a3849398539543914387a175a18571a4715471a371537143717031) = box27686_4_gram603_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a6536352809153719741973198409140321084a787a352732173a07380736372a3414031327087a3849398539543914387a175a18571a4715471a371537143717031 box27686_4_gram603_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a653 box27686_4_gram603_run32_eq (box27686_4_gram603_run64_eq))

def box27686_4_gram603 : Tree 12 := .close 78 0xa09490a3a983a073a3828261a940984086b984a798b661a584938732809196718261a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217376a2a6219840321061a58493a27321738073a6536352809153719741973198409140321084a787a352732173a07380736372a3414031327087a3849398539543914387a175a18571a4715471a371537143717031
private theorem box27686_4_gram603_checked : box27686_4_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram603_run (by decide +kernel)

def box27686_4_gram601 : Tree 12 := .split 0 0x0 1 7 (-74802887105749) box27686_4_gram602 box27686_4_gram603
private theorem box27686_4_gram601_checked : box27686_4_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram601_run box27686_4_gram601_left_eq box27686_4_gram601_right_eq box27686_4_gram602_checked box27686_4_gram603_checked

def box27686_4_gram597 : Tree 12 := .split 2 0x75a1a941 3 7 (23158956529644) box27686_4_gram598 box27686_4_gram601
private theorem box27686_4_gram597_checked : box27686_4_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram597_run box27686_4_gram597_left_eq box27686_4_gram597_right_eq box27686_4_gram598_checked box27686_4_gram601_checked

def box27686_4_gram589 : Tree 12 := .split 7 0x9230437195414375a47154717031 1 10 (133852244287610) box27686_4_gram590 box27686_4_gram597
theorem box27686_4_gram589_checked : box27686_4_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram589_run box27686_4_gram589_left_eq box27686_4_gram589_right_eq box27686_4_gram590_checked box27686_4_gram597_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
