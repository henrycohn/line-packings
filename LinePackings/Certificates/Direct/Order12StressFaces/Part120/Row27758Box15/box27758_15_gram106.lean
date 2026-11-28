module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_15_gram106_run : box27758_15_gram105_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram105_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram105_left

private def box27758_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram105_left 0 0 4 6 (-99733248854098) false).map Grid.toRows)
private def box27758_15_gram106_left : Option (Grid 12) := box27758_15_gram106_leftRows.map Grid.ofRows
private theorem box27758_15_gram106_left_eq : splitChild? row27758Orientation.signs box27758_15_gram105_left 0 0 4 6 (-99733248854098) false = box27758_15_gram106_left := by decide +kernel

private def box27758_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram105_left 0 0 4 6 (-99733248854098) true).map Grid.toRows)
private def box27758_15_gram106_right : Option (Grid 12) := box27758_15_gram106_rightRows.map Grid.ofRows
private theorem box27758_15_gram106_right_eq : splitChild? row27758Orientation.signs box27758_15_gram105_left 0 0 4 6 (-99733248854098) true = box27758_15_gram106_right := by decide +kernel

private theorem box27758_15_gram107_run : box27758_15_gram106_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram106_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram106_left

private def box27758_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram106_left 0 0 1 9 (152808028857206) false).map Grid.toRows)
private def box27758_15_gram107_left : Option (Grid 12) := box27758_15_gram107_leftRows.map Grid.ofRows
private theorem box27758_15_gram107_left_eq : splitChild? row27758Orientation.signs box27758_15_gram106_left 0 0 1 9 (152808028857206) false = box27758_15_gram107_left := by decide +kernel

private def box27758_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram106_left 0 0 1 9 (152808028857206) true).map Grid.toRows)
private def box27758_15_gram107_right : Option (Grid 12) := box27758_15_gram107_rightRows.map Grid.ofRows
private theorem box27758_15_gram107_right_eq : splitChild? row27758Orientation.signs box27758_15_gram106_left 0 0 1 9 (152808028857206) true = box27758_15_gram107_right := by decide +kernel

private def box27758_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram107_left.bind (run row27758Orientation.signs 10 0x5341403182307584859343815341819343919541))).map Grid.toRows)
private def box27758_15_gram108_run0 : Option (Grid 12) := box27758_15_gram108_run0Rows.map Grid.ofRows
private theorem box27758_15_gram108_run0_eq : (box27758_15_gram107_left.bind (run row27758Orientation.signs 10 0x5341403182307584859343815341819343919541)) = box27758_15_gram108_run0 := by decide +kernel

private theorem box27758_15_gram108_run : box27758_15_gram107_left.bind (run row27758Orientation.signs 10 0x5341403182307584859343815341819343919541) = box27758_15_gram108_run0 :=
  box27758_15_gram108_run0_eq

private def box27758_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_run0 0 0 4 6 (-110729809733632) false).map Grid.toRows)
private def box27758_15_gram108_left : Option (Grid 12) := box27758_15_gram108_leftRows.map Grid.ofRows
private theorem box27758_15_gram108_left_eq : splitChild? row27758Orientation.signs box27758_15_gram108_run0 0 0 4 6 (-110729809733632) false = box27758_15_gram108_left := by decide +kernel

private def box27758_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_run0 0 0 4 6 (-110729809733632) true).map Grid.toRows)
private def box27758_15_gram108_right : Option (Grid 12) := box27758_15_gram108_rightRows.map Grid.ofRows
private theorem box27758_15_gram108_right_eq : splitChild? row27758Orientation.signs box27758_15_gram108_run0 0 0 4 6 (-110729809733632) true = box27758_15_gram108_right := by decide +kernel

private theorem box27758_15_gram109_run : box27758_15_gram108_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram108_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram108_left

private def box27758_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_left 0 0 1 9 (143326224058501) false).map Grid.toRows)
private def box27758_15_gram109_left : Option (Grid 12) := box27758_15_gram109_leftRows.map Grid.ofRows
private theorem box27758_15_gram109_left_eq : splitChild? row27758Orientation.signs box27758_15_gram108_left 0 0 1 9 (143326224058501) false = box27758_15_gram109_left := by decide +kernel

private def box27758_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_left 0 0 1 9 (143326224058501) true).map Grid.toRows)
private def box27758_15_gram109_right : Option (Grid 12) := box27758_15_gram109_rightRows.map Grid.ofRows
private theorem box27758_15_gram109_right_eq : splitChild? row27758Orientation.signs box27758_15_gram108_left 0 0 1 9 (143326224058501) true = box27758_15_gram109_right := by decide +kernel

private def box27758_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram109_left.bind (run row27758Orientation.signs 25 0x85b787417540713087107310b584736470548593706280917641534180314031762061946094705481934391509195419031))).map Grid.toRows)
private def box27758_15_gram110_run0 : Option (Grid 12) := box27758_15_gram110_run0Rows.map Grid.ofRows
private theorem box27758_15_gram110_run0_eq : (box27758_15_gram109_left.bind (run row27758Orientation.signs 25 0x85b787417540713087107310b584736470548593706280917641534180314031762061946094705481934391509195419031)) = box27758_15_gram110_run0 := by decide +kernel

private theorem box27758_15_gram110_run : box27758_15_gram109_left.bind (run row27758Orientation.signs 25 0x85b787417540713087107310b584736470548593706280917641534180314031762061946094705481934391509195419031) = box27758_15_gram110_run0 :=
  box27758_15_gram110_run0_eq

def box27758_15_gram110 : Tree 12 := .close 25 0x85b787417540713087107310b584736470548593706280917641534180314031762061946094705481934391509195419031
private theorem box27758_15_gram110_checked : box27758_15_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram110_run (by decide +kernel)

private def box27758_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram109_right.bind (run row27758Orientation.signs 32 0x85bab574a861a8418541b480a165759465749764b073b07270627621849021807594719497647364a1647081a46182618741764180314031762121607620b398a165659461946094b984705484938193864380434391509195419031))).map Grid.toRows)
private def box27758_15_gram111_run0 : Option (Grid 12) := box27758_15_gram111_run0Rows.map Grid.ofRows
private theorem box27758_15_gram111_run0_eq : (box27758_15_gram109_right.bind (run row27758Orientation.signs 32 0x85bab574a861a8418541b480a165759465749764b073b07270627621849021807594719497647364a1647081a46182618741764180314031762121607620b398a165659461946094b984705484938193864380434391509195419031)) = box27758_15_gram111_run0 := by decide +kernel

private def box27758_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram111_run0.bind (run row27758Orientation.signs 14 0x85bab574a861a8418541b480a165759465749764b073b07270627621))).map Grid.toRows)
private def box27758_15_gram111_run32 : Option (Grid 12) := box27758_15_gram111_run32Rows.map Grid.ofRows
private theorem box27758_15_gram111_run32_eq : (box27758_15_gram111_run0.bind (run row27758Orientation.signs 14 0x85bab574a861a8418541b480a165759465749764b073b07270627621)) = box27758_15_gram111_run32 := by decide +kernel

private theorem box27758_15_gram111_run : box27758_15_gram109_right.bind (run row27758Orientation.signs 46 0x85bab574a861a8418541b480a165759465749764b073b07270627621849021807594719497647364a1647081a46182618741764180314031762121607620b398a165659461946094b984705484938193864380434391509195419031) = box27758_15_gram111_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x85bab574a861a8418541b480a165759465749764b073b07270627621849021807594719497647364a1647081a46182618741764180314031762121607620b398a165659461946094b984705484938193864380434391509195419031 box27758_15_gram111_run0_eq (box27758_15_gram111_run32_eq)

def box27758_15_gram111 : Tree 12 := .close 46 0x85bab574a861a8418541b480a165759465749764b073b07270627621849021807594719497647364a1647081a46182618741764180314031762121607620b398a165659461946094b984705484938193864380434391509195419031
private theorem box27758_15_gram111_checked : box27758_15_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram111_run (by decide +kernel)

def box27758_15_gram109 : Tree 12 := .split 0 0x0 1 9 (143326224058501) box27758_15_gram110 box27758_15_gram111
private theorem box27758_15_gram109_checked : box27758_15_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram109_run box27758_15_gram109_left_eq box27758_15_gram109_right_eq box27758_15_gram110_checked box27758_15_gram111_checked

private theorem box27758_15_gram112_run : box27758_15_gram108_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram108_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram108_right

private def box27758_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_right 0 0 1 9 (143326224058501) false).map Grid.toRows)
private def box27758_15_gram112_left : Option (Grid 12) := box27758_15_gram112_leftRows.map Grid.ofRows
private theorem box27758_15_gram112_left_eq : splitChild? row27758Orientation.signs box27758_15_gram108_right 0 0 1 9 (143326224058501) false = box27758_15_gram112_left := by decide +kernel

private def box27758_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram108_right 0 0 1 9 (143326224058501) true).map Grid.toRows)
private def box27758_15_gram112_right : Option (Grid 12) := box27758_15_gram112_rightRows.map Grid.ofRows
private theorem box27758_15_gram112_right_eq : splitChild? row27758Orientation.signs box27758_15_gram108_right 0 0 1 9 (143326224058501) true = box27758_15_gram112_right := by decide +kernel

private def box27758_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram112_left.bind (run row27758Orientation.signs 26 0x7054762121607620b398a1656094b984b58475847054859340818541654153418031403161948193849143918091509195419031))).map Grid.toRows)
private def box27758_15_gram113_run0 : Option (Grid 12) := box27758_15_gram113_run0Rows.map Grid.ofRows
private theorem box27758_15_gram113_run0_eq : (box27758_15_gram112_left.bind (run row27758Orientation.signs 26 0x7054762121607620b398a1656094b984b58475847054859340818541654153418031403161948193849143918091509195419031)) = box27758_15_gram113_run0 := by decide +kernel

private theorem box27758_15_gram113_run : box27758_15_gram112_left.bind (run row27758Orientation.signs 26 0x7054762121607620b398a1656094b984b58475847054859340818541654153418031403161948193849143918091509195419031) = box27758_15_gram113_run0 :=
  box27758_15_gram113_run0_eq

private def box27758_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram113_run0 0 0 4 6 (-105231529293865) false).map Grid.toRows)
private def box27758_15_gram113_left : Option (Grid 12) := box27758_15_gram113_leftRows.map Grid.ofRows
private theorem box27758_15_gram113_left_eq : splitChild? row27758Orientation.signs box27758_15_gram113_run0 0 0 4 6 (-105231529293865) false = box27758_15_gram113_left := by decide +kernel

private def box27758_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram113_run0 0 0 4 6 (-105231529293865) true).map Grid.toRows)
private def box27758_15_gram113_right : Option (Grid 12) := box27758_15_gram113_rightRows.map Grid.ofRows
private theorem box27758_15_gram113_right_eq : splitChild? row27758Orientation.signs box27758_15_gram113_run0 0 0 4 6 (-105231529293865) true = box27758_15_gram113_right := by decide +kernel

private def box27758_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram113_left.bind (run row27758Orientation.signs 32 0xa481a4518451a841a160a45085baa085a16565745074b56360727062b671a861a061a8418641764165417620b1a5a16575946594639471946194609465749764a164a06460727062a4617641))).map Grid.toRows)
private def box27758_15_gram114_run0 : Option (Grid 12) := box27758_15_gram114_run0Rows.map Grid.ofRows
private theorem box27758_15_gram114_run0_eq : (box27758_15_gram113_left.bind (run row27758Orientation.signs 32 0xa481a4518451a841a160a45085baa085a16565745074b56360727062b671a861a061a8418641764165417620b1a5a16575946594639471946194609465749764a164a06460727062a4617641)) = box27758_15_gram114_run0 := by decide +kernel

private def box27758_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram114_run0.bind (run row27758Orientation.signs 6 0xa481a4518451a841a160a450))).map Grid.toRows)
private def box27758_15_gram114_run32 : Option (Grid 12) := box27758_15_gram114_run32Rows.map Grid.ofRows
private theorem box27758_15_gram114_run32_eq : (box27758_15_gram114_run0.bind (run row27758Orientation.signs 6 0xa481a4518451a841a160a450)) = box27758_15_gram114_run32 := by decide +kernel

private theorem box27758_15_gram114_run : box27758_15_gram113_left.bind (run row27758Orientation.signs 38 0xa481a4518451a841a160a45085baa085a16565745074b56360727062b671a861a061a8418641764165417620b1a5a16575946594639471946194609465749764a164a06460727062a4617641) = box27758_15_gram114_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0xa481a4518451a841a160a45085baa085a16565745074b56360727062b671a861a061a8418641764165417620b1a5a16575946594639471946194609465749764a164a06460727062a4617641 box27758_15_gram114_run0_eq (box27758_15_gram114_run32_eq)

def box27758_15_gram114 : Tree 12 := .close 38 0xa481a4518451a841a160a45085baa085a16565745074b56360727062b671a861a061a8418641764165417620b1a5a16575946594639471946194609465749764a164a06460727062a4617641
private theorem box27758_15_gram114_checked : box27758_15_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram114_run (by decide +kernel)

private def box27758_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram113_right.bind (run row27758Orientation.signs 24 0x85bab563b671a841a450b1a5a165719465749764a164a064a461a0617641654176212160a16565946394619460946574))).map Grid.toRows)
private def box27758_15_gram115_run0 : Option (Grid 12) := box27758_15_gram115_run0Rows.map Grid.ofRows
private theorem box27758_15_gram115_run0_eq : (box27758_15_gram113_right.bind (run row27758Orientation.signs 24 0x85bab563b671a841a450b1a5a165719465749764a164a064a461a0617641654176212160a16565946394619460946574)) = box27758_15_gram115_run0 := by decide +kernel

private theorem box27758_15_gram115_run : box27758_15_gram113_right.bind (run row27758Orientation.signs 24 0x85bab563b671a841a450b1a5a165719465749764a164a064a461a0617641654176212160a16565946394619460946574) = box27758_15_gram115_run0 :=
  box27758_15_gram115_run0_eq

def box27758_15_gram115 : Tree 12 := .close 24 0x85bab563b671a841a450b1a5a165719465749764a164a064a461a0617641654176212160a16565946394619460946574
private theorem box27758_15_gram115_checked : box27758_15_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram115_run (by decide +kernel)

def box27758_15_gram113 : Tree 12 := .split 26 0x7054762121607620b398a1656094b984b58475847054859340818541654153418031403161948193849143918091509195419031 4 6 (-105231529293865) box27758_15_gram114 box27758_15_gram115
private theorem box27758_15_gram113_checked : box27758_15_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram113_run box27758_15_gram113_left_eq box27758_15_gram113_right_eq box27758_15_gram114_checked box27758_15_gram115_checked

private def box27758_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram112_right.bind (run row27758Orientation.signs 32 0x85bab584a8618541a8218490b480a1656574b083b07240818271a261762184902180b398a1657594b984976470548491826187418641654180314031762121607620b495619470946094b5847584705485938493819343918091509195419031))).map Grid.toRows)
private def box27758_15_gram116_run0 : Option (Grid 12) := box27758_15_gram116_run0Rows.map Grid.ofRows
private theorem box27758_15_gram116_run0_eq : (box27758_15_gram112_right.bind (run row27758Orientation.signs 32 0x85bab584a8618541a8218490b480a1656574b083b07240818271a261762184902180b398a1657594b984976470548491826187418641654180314031762121607620b495619470946094b5847584705485938493819343918091509195419031)) = box27758_15_gram116_run0 := by decide +kernel

private def box27758_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram116_run0.bind (run row27758Orientation.signs 16 0x85bab584a8618541a8218490b480a1656574b083b07240818271a26176218490))).map Grid.toRows)
private def box27758_15_gram116_run32 : Option (Grid 12) := box27758_15_gram116_run32Rows.map Grid.ofRows
private theorem box27758_15_gram116_run32_eq : (box27758_15_gram116_run0.bind (run row27758Orientation.signs 16 0x85bab584a8618541a8218490b480a1656574b083b07240818271a26176218490)) = box27758_15_gram116_run32 := by decide +kernel

private theorem box27758_15_gram116_run : box27758_15_gram112_right.bind (run row27758Orientation.signs 48 0x85bab584a8618541a8218490b480a1656574b083b07240818271a261762184902180b398a1657594b984976470548491826187418641654180314031762121607620b495619470946094b5847584705485938493819343918091509195419031) = box27758_15_gram116_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x85bab584a8618541a8218490b480a1656574b083b07240818271a261762184902180b398a1657594b984976470548491826187418641654180314031762121607620b495619470946094b5847584705485938493819343918091509195419031 box27758_15_gram116_run0_eq (box27758_15_gram116_run32_eq)

def box27758_15_gram116 : Tree 12 := .close 48 0x85bab584a8618541a8218490b480a1656574b083b07240818271a261762184902180b398a1657594b984976470548491826187418641654180314031762121607620b495619470946094b5847584705485938493819343918091509195419031
private theorem box27758_15_gram116_checked : box27758_15_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram116_run (by decide +kernel)

def box27758_15_gram112 : Tree 12 := .split 0 0x0 1 9 (143326224058501) box27758_15_gram113 box27758_15_gram116
private theorem box27758_15_gram112_checked : box27758_15_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram112_run box27758_15_gram112_left_eq box27758_15_gram112_right_eq box27758_15_gram113_checked box27758_15_gram116_checked

def box27758_15_gram108 : Tree 12 := .split 10 0x5341403182307584859343815341819343919541 4 6 (-110729809733632) box27758_15_gram109 box27758_15_gram112
private theorem box27758_15_gram108_checked : box27758_15_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram108_run box27758_15_gram108_left_eq box27758_15_gram108_right_eq box27758_15_gram109_checked box27758_15_gram112_checked

private def box27758_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram107_right.bind (run row27758Orientation.signs 12 0x408184904081849040818271803184938193439180919031))).map Grid.toRows)
private def box27758_15_gram117_run0 : Option (Grid 12) := box27758_15_gram117_run0Rows.map Grid.ofRows
private theorem box27758_15_gram117_run0_eq : (box27758_15_gram107_right.bind (run row27758Orientation.signs 12 0x408184904081849040818271803184938193439180919031)) = box27758_15_gram117_run0 := by decide +kernel

private theorem box27758_15_gram117_run : box27758_15_gram107_right.bind (run row27758Orientation.signs 12 0x408184904081849040818271803184938193439180919031) = box27758_15_gram117_run0 :=
  box27758_15_gram117_run0_eq

private def box27758_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram117_run0 0 0 4 6 (-110729809733632) false).map Grid.toRows)
private def box27758_15_gram117_left : Option (Grid 12) := box27758_15_gram117_leftRows.map Grid.ofRows
private theorem box27758_15_gram117_left_eq : splitChild? row27758Orientation.signs box27758_15_gram117_run0 0 0 4 6 (-110729809733632) false = box27758_15_gram117_left := by decide +kernel

private def box27758_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram117_run0 0 0 4 6 (-110729809733632) true).map Grid.toRows)
private def box27758_15_gram117_right : Option (Grid 12) := box27758_15_gram117_rightRows.map Grid.ofRows
private theorem box27758_15_gram117_right_eq : splitChild? row27758Orientation.signs box27758_15_gram117_run0 0 0 4 6 (-110729809733632) true = box27758_15_gram117_right := by decide +kernel

private def box27758_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram117_left.bind (run row27758Orientation.signs 32 0xb398b984b07270818741b4807164b083a82176212180b398b9847164b07270818271a261826187417621b4802180a1657164b0727081826187417621218082612180b0838261864165412160b39861946094b984))).map Grid.toRows)
private def box27758_15_gram118_run0 : Option (Grid 12) := box27758_15_gram118_run0Rows.map Grid.ofRows
private theorem box27758_15_gram118_run0_eq : (box27758_15_gram117_left.bind (run row27758Orientation.signs 32 0xb398b984b07270818741b4807164b083a82176212180b398b9847164b07270818271a261826187417621b4802180a1657164b0727081826187417621218082612180b0838261864165412160b39861946094b984)) = box27758_15_gram118_run0 := by decide +kernel

private def box27758_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram118_run0.bind (run row27758Orientation.signs 10 0xb398b984b07270818741b4807164b083a8217621))).map Grid.toRows)
private def box27758_15_gram118_run32 : Option (Grid 12) := box27758_15_gram118_run32Rows.map Grid.ofRows
private theorem box27758_15_gram118_run32_eq : (box27758_15_gram118_run0.bind (run row27758Orientation.signs 10 0xb398b984b07270818741b4807164b083a8217621)) = box27758_15_gram118_run32 := by decide +kernel

private theorem box27758_15_gram118_run : box27758_15_gram117_left.bind (run row27758Orientation.signs 42 0xb398b984b07270818741b4807164b083a82176212180b398b9847164b07270818271a261826187417621b4802180a1657164b0727081826187417621218082612180b0838261864165412160b39861946094b984) = box27758_15_gram118_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0xb398b984b07270818741b4807164b083a82176212180b398b9847164b07270818271a261826187417621b4802180a1657164b0727081826187417621218082612180b0838261864165412160b39861946094b984 box27758_15_gram118_run0_eq (box27758_15_gram118_run32_eq)

private def box27758_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram118_run32 0 0 1 9 (162289833655911) false).map Grid.toRows)
private def box27758_15_gram118_left : Option (Grid 12) := box27758_15_gram118_leftRows.map Grid.ofRows
private theorem box27758_15_gram118_left_eq : splitChild? row27758Orientation.signs box27758_15_gram118_run32 0 0 1 9 (162289833655911) false = box27758_15_gram118_left := by decide +kernel

private def box27758_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram118_run32 0 0 1 9 (162289833655911) true).map Grid.toRows)
private def box27758_15_gram118_right : Option (Grid 12) := box27758_15_gram118_rightRows.map Grid.ofRows
private theorem box27758_15_gram118_right_eq : splitChild? row27758Orientation.signs box27758_15_gram118_run32 0 0 1 9 (162289833655911) true = box27758_15_gram118_right := by decide +kernel

private def box27758_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram118_left.bind (run row27758Orientation.signs 21 0x908440818451849085bab5844081a8618641854180318490b480a1656594619481938093b08395419031))).map Grid.toRows)
private def box27758_15_gram119_run0 : Option (Grid 12) := box27758_15_gram119_run0Rows.map Grid.ofRows
private theorem box27758_15_gram119_run0_eq : (box27758_15_gram118_left.bind (run row27758Orientation.signs 21 0x908440818451849085bab5844081a8618641854180318490b480a1656594619481938093b08395419031)) = box27758_15_gram119_run0 := by decide +kernel

private theorem box27758_15_gram119_run : box27758_15_gram118_left.bind (run row27758Orientation.signs 21 0x908440818451849085bab5844081a8618641854180318490b480a1656594619481938093b08395419031) = box27758_15_gram119_run0 :=
  box27758_15_gram119_run0_eq

def box27758_15_gram119 : Tree 12 := .close 21 0x908440818451849085bab5844081a8618641854180318490b480a1656594619481938093b08395419031
private theorem box27758_15_gram119_checked : box27758_15_gram119.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram119_run (by decide +kernel)

private def box27758_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram118_right.bind (run row27758Orientation.signs 13 0x85bab584a861864185418490b480a16565946194809395419031))).map Grid.toRows)
private def box27758_15_gram120_run0 : Option (Grid 12) := box27758_15_gram120_run0Rows.map Grid.ofRows
private theorem box27758_15_gram120_run0_eq : (box27758_15_gram118_right.bind (run row27758Orientation.signs 13 0x85bab584a861864185418490b480a16565946194809395419031)) = box27758_15_gram120_run0 := by decide +kernel

private theorem box27758_15_gram120_run : box27758_15_gram118_right.bind (run row27758Orientation.signs 13 0x85bab584a861864185418490b480a16565946194809395419031) = box27758_15_gram120_run0 :=
  box27758_15_gram120_run0_eq

def box27758_15_gram120 : Tree 12 := .close 13 0x85bab584a861864185418490b480a16565946194809395419031
private theorem box27758_15_gram120_checked : box27758_15_gram120.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram120_run (by decide +kernel)

def box27758_15_gram118 : Tree 12 := .split 42 0xb398b984b07270818741b4807164b083a82176212180b398b9847164b07270818271a261826187417621b4802180a1657164b0727081826187417621218082612180b0838261864165412160b39861946094b984 1 9 (162289833655911) box27758_15_gram119 box27758_15_gram120
private theorem box27758_15_gram118_checked : box27758_15_gram118.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram118_run box27758_15_gram118_left_eq box27758_15_gram118_right_eq box27758_15_gram119_checked box27758_15_gram120_checked

private def box27758_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram117_right.bind (run row27758Orientation.signs 11 0x8261a821a2612180a165826186416541216061946094))).map Grid.toRows)
private def box27758_15_gram121_run0 : Option (Grid 12) := box27758_15_gram121_run0Rows.map Grid.ofRows
private theorem box27758_15_gram121_run0_eq : (box27758_15_gram117_right.bind (run row27758Orientation.signs 11 0x8261a821a2612180a165826186416541216061946094)) = box27758_15_gram121_run0 := by decide +kernel

private theorem box27758_15_gram121_run : box27758_15_gram117_right.bind (run row27758Orientation.signs 11 0x8261a821a2612180a165826186416541216061946094) = box27758_15_gram121_run0 :=
  box27758_15_gram121_run0_eq

private def box27758_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram121_run0 0 0 1 9 (162289833655911) false).map Grid.toRows)
private def box27758_15_gram121_left : Option (Grid 12) := box27758_15_gram121_leftRows.map Grid.ofRows
private theorem box27758_15_gram121_left_eq : splitChild? row27758Orientation.signs box27758_15_gram121_run0 0 0 1 9 (162289833655911) false = box27758_15_gram121_left := by decide +kernel

private def box27758_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram121_run0 0 0 1 9 (162289833655911) true).map Grid.toRows)
private def box27758_15_gram121_right : Option (Grid 12) := box27758_15_gram121_rightRows.map Grid.ofRows
private theorem box27758_15_gram121_right_eq : splitChild? row27758Orientation.signs box27758_15_gram121_run0 0 0 1 9 (162289833655911) true = box27758_15_gram121_right := by decide +kernel

private def box27758_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram121_left.bind (run row27758Orientation.signs 12 0x85bab584a861864185418490a16565946194819395419031))).map Grid.toRows)
private def box27758_15_gram122_run0 : Option (Grid 12) := box27758_15_gram122_run0Rows.map Grid.ofRows
private theorem box27758_15_gram122_run0_eq : (box27758_15_gram121_left.bind (run row27758Orientation.signs 12 0x85bab584a861864185418490a16565946194819395419031)) = box27758_15_gram122_run0 := by decide +kernel

private theorem box27758_15_gram122_run : box27758_15_gram121_left.bind (run row27758Orientation.signs 12 0x85bab584a861864185418490a16565946194819395419031) = box27758_15_gram122_run0 :=
  box27758_15_gram122_run0_eq

def box27758_15_gram122 : Tree 12 := .close 12 0x85bab584a861864185418490a16565946194819395419031
private theorem box27758_15_gram122_checked : box27758_15_gram122.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram122_run (by decide +kernel)

private def box27758_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram121_right.bind (run row27758Orientation.signs 21 0x109661a5a185a18282a1a281a861a26182618641854184902180a186a165659461948193809395419031))).map Grid.toRows)
private def box27758_15_gram123_run0 : Option (Grid 12) := box27758_15_gram123_run0Rows.map Grid.ofRows
private theorem box27758_15_gram123_run0_eq : (box27758_15_gram121_right.bind (run row27758Orientation.signs 21 0x109661a5a185a18282a1a281a861a26182618641854184902180a186a165659461948193809395419031)) = box27758_15_gram123_run0 := by decide +kernel

private theorem box27758_15_gram123_run : box27758_15_gram121_right.bind (run row27758Orientation.signs 21 0x109661a5a185a18282a1a281a861a26182618641854184902180a186a165659461948193809395419031) = box27758_15_gram123_run0 :=
  box27758_15_gram123_run0_eq

def box27758_15_gram123 : Tree 12 := .close 21 0x109661a5a185a18282a1a281a861a26182618641854184902180a186a165659461948193809395419031
private theorem box27758_15_gram123_checked : box27758_15_gram123.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram123_run (by decide +kernel)

def box27758_15_gram121 : Tree 12 := .split 11 0x8261a821a2612180a165826186416541216061946094 1 9 (162289833655911) box27758_15_gram122 box27758_15_gram123
private theorem box27758_15_gram121_checked : box27758_15_gram121.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram121_run box27758_15_gram121_left_eq box27758_15_gram121_right_eq box27758_15_gram122_checked box27758_15_gram123_checked

def box27758_15_gram117 : Tree 12 := .split 12 0x408184904081849040818271803184938193439180919031 4 6 (-110729809733632) box27758_15_gram118 box27758_15_gram121
private theorem box27758_15_gram117_checked : box27758_15_gram117.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram117_run box27758_15_gram117_left_eq box27758_15_gram117_right_eq box27758_15_gram118_checked box27758_15_gram121_checked

def box27758_15_gram107 : Tree 12 := .split 0 0x0 1 9 (152808028857206) box27758_15_gram108 box27758_15_gram117
private theorem box27758_15_gram107_checked : box27758_15_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram107_run box27758_15_gram107_left_eq box27758_15_gram107_right_eq box27758_15_gram108_checked box27758_15_gram117_checked

private theorem box27758_15_gram124_run : box27758_15_gram106_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram106_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram106_right

private def box27758_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram106_right 0 0 1 9 (152808028857206) false).map Grid.toRows)
private def box27758_15_gram124_left : Option (Grid 12) := box27758_15_gram124_leftRows.map Grid.ofRows
private theorem box27758_15_gram124_left_eq : splitChild? row27758Orientation.signs box27758_15_gram106_right 0 0 1 9 (152808028857206) false = box27758_15_gram124_left := by decide +kernel

private def box27758_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram106_right 0 0 1 9 (152808028857206) true).map Grid.toRows)
private def box27758_15_gram124_right : Option (Grid 12) := box27758_15_gram124_rightRows.map Grid.ofRows
private theorem box27758_15_gram124_right_eq : splitChild? row27758Orientation.signs box27758_15_gram106_right 0 0 1 9 (152808028857206) true = box27758_15_gram124_right := by decide +kernel

private def box27758_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram124_left.bind (run row27758Orientation.signs 2 0x53414391))).map Grid.toRows)
private def box27758_15_gram125_run0 : Option (Grid 12) := box27758_15_gram125_run0Rows.map Grid.ofRows
private theorem box27758_15_gram125_run0_eq : (box27758_15_gram124_left.bind (run row27758Orientation.signs 2 0x53414391)) = box27758_15_gram125_run0 := by decide +kernel

private theorem box27758_15_gram125_run : box27758_15_gram124_left.bind (run row27758Orientation.signs 2 0x53414391) = box27758_15_gram125_run0 :=
  box27758_15_gram125_run0_eq

private def box27758_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_run0 0 0 4 6 (-88736687974564) false).map Grid.toRows)
private def box27758_15_gram125_left : Option (Grid 12) := box27758_15_gram125_leftRows.map Grid.ofRows
private theorem box27758_15_gram125_left_eq : splitChild? row27758Orientation.signs box27758_15_gram125_run0 0 0 4 6 (-88736687974564) false = box27758_15_gram125_left := by decide +kernel

private def box27758_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_run0 0 0 4 6 (-88736687974564) true).map Grid.toRows)
private def box27758_15_gram125_right : Option (Grid 12) := box27758_15_gram125_rightRows.map Grid.ofRows
private theorem box27758_15_gram125_right_eq : splitChild? row27758Orientation.signs box27758_15_gram125_run0 0 0 4 6 (-88736687974564) true = box27758_15_gram125_right := by decide +kernel

private theorem box27758_15_gram126_run : box27758_15_gram125_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram125_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram125_left

private def box27758_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_left 0 0 1 9 (143326224058501) false).map Grid.toRows)
private def box27758_15_gram126_left : Option (Grid 12) := box27758_15_gram126_leftRows.map Grid.ofRows
private theorem box27758_15_gram126_left_eq : splitChild? row27758Orientation.signs box27758_15_gram125_left 0 0 1 9 (143326224058501) false = box27758_15_gram126_left := by decide +kernel

private def box27758_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_left 0 0 1 9 (143326224058501) true).map Grid.toRows)
private def box27758_15_gram126_right : Option (Grid 12) := box27758_15_gram126_rightRows.map Grid.ofRows
private theorem box27758_15_gram126_right_eq : splitChild? row27758Orientation.signs box27758_15_gram125_left 0 0 1 9 (143326224058501) true = box27758_15_gram126_right := by decide +kernel

private def box27758_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram126_left.bind (run row27758Orientation.signs 18 0xa064a061a1656094b58485938091654153414031a4956194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram127_run0 : Option (Grid 12) := box27758_15_gram127_run0Rows.map Grid.ofRows
private theorem box27758_15_gram127_run0_eq : (box27758_15_gram126_left.bind (run row27758Orientation.signs 18 0xa064a061a1656094b58485938091654153414031a4956194849381934391509195419031)) = box27758_15_gram127_run0 := by decide +kernel

private theorem box27758_15_gram127_run : box27758_15_gram126_left.bind (run row27758Orientation.signs 18 0xa064a061a1656094b58485938091654153414031a4956194849381934391509195419031) = box27758_15_gram127_run0 :=
  box27758_15_gram127_run0_eq

private def box27758_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram127_run0 0 0 4 6 (-94234968414331) false).map Grid.toRows)
private def box27758_15_gram127_left : Option (Grid 12) := box27758_15_gram127_leftRows.map Grid.ofRows
private theorem box27758_15_gram127_left_eq : splitChild? row27758Orientation.signs box27758_15_gram127_run0 0 0 4 6 (-94234968414331) false = box27758_15_gram127_left := by decide +kernel

private def box27758_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram127_run0 0 0 4 6 (-94234968414331) true).map Grid.toRows)
private def box27758_15_gram127_right : Option (Grid 12) := box27758_15_gram127_rightRows.map Grid.ofRows
private theorem box27758_15_gram127_right_eq : splitChild? row27758Orientation.signs box27758_15_gram127_run0 0 0 4 6 (-94234968414331) true = box27758_15_gram127_right := by decide +kernel

private def box27758_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram127_left.bind (run row27758Orientation.signs 14 0x958185baa841a450a165a164a064a0616541a165659461946094a164))).map Grid.toRows)
private def box27758_15_gram128_run0 : Option (Grid 12) := box27758_15_gram128_run0Rows.map Grid.ofRows
private theorem box27758_15_gram128_run0_eq : (box27758_15_gram127_left.bind (run row27758Orientation.signs 14 0x958185baa841a450a165a164a064a0616541a165659461946094a164)) = box27758_15_gram128_run0 := by decide +kernel

private theorem box27758_15_gram128_run : box27758_15_gram127_left.bind (run row27758Orientation.signs 14 0x958185baa841a450a165a164a064a0616541a165659461946094a164) = box27758_15_gram128_run0 :=
  box27758_15_gram128_run0_eq

def box27758_15_gram128 : Tree 12 := .close 14 0x958185baa841a450a165a164a064a0616541a165659461946094a164
private theorem box27758_15_gram128_checked : box27758_15_gram128.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram128_run (by decide +kernel)

private def box27758_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram127_right.bind (run row27758Orientation.signs 20 0xa4818451a45085baa18686a5a085a165a084a861a461a061a84186416541a450a165659461946541))).map Grid.toRows)
private def box27758_15_gram129_run0 : Option (Grid 12) := box27758_15_gram129_run0Rows.map Grid.ofRows
private theorem box27758_15_gram129_run0_eq : (box27758_15_gram127_right.bind (run row27758Orientation.signs 20 0xa4818451a45085baa18686a5a085a165a084a861a461a061a84186416541a450a165659461946541)) = box27758_15_gram129_run0 := by decide +kernel

private theorem box27758_15_gram129_run : box27758_15_gram127_right.bind (run row27758Orientation.signs 20 0xa4818451a45085baa18686a5a085a165a084a861a461a061a84186416541a450a165659461946541) = box27758_15_gram129_run0 :=
  box27758_15_gram129_run0_eq

def box27758_15_gram129 : Tree 12 := .close 20 0xa4818451a45085baa18686a5a085a165a084a861a461a061a84186416541a450a165659461946541
private theorem box27758_15_gram129_checked : box27758_15_gram129.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram129_run (by decide +kernel)

def box27758_15_gram127 : Tree 12 := .split 18 0xa064a061a1656094b58485938091654153414031a4956194849381934391509195419031 4 6 (-94234968414331) box27758_15_gram128 box27758_15_gram129
private theorem box27758_15_gram127_checked : box27758_15_gram127.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram127_run box27758_15_gram127_left_eq box27758_15_gram127_right_eq box27758_15_gram128_checked box27758_15_gram129_checked

private def box27758_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram126_right.bind (run row27758Orientation.signs 31 0x85bab584a861a8418541b480a186a895a165b083b07284917081a461874186418541654180314031b398a16565946194b984849381936543804343919541))).map Grid.toRows)
private def box27758_15_gram130_run0 : Option (Grid 12) := box27758_15_gram130_run0Rows.map Grid.ofRows
private theorem box27758_15_gram130_run0_eq : (box27758_15_gram126_right.bind (run row27758Orientation.signs 31 0x85bab584a861a8418541b480a186a895a165b083b07284917081a461874186418541654180314031b398a16565946194b984849381936543804343919541)) = box27758_15_gram130_run0 := by decide +kernel

private theorem box27758_15_gram130_run : box27758_15_gram126_right.bind (run row27758Orientation.signs 31 0x85bab584a861a8418541b480a186a895a165b083b07284917081a461874186418541654180314031b398a16565946194b984849381936543804343919541) = box27758_15_gram130_run0 :=
  box27758_15_gram130_run0_eq

def box27758_15_gram130 : Tree 12 := .close 31 0x85bab584a861a8418541b480a186a895a165b083b07284917081a461874186418541654180314031b398a16565946194b984849381936543804343919541
private theorem box27758_15_gram130_checked : box27758_15_gram130.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram126_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram130_run (by decide +kernel)

def box27758_15_gram126 : Tree 12 := .split 0 0x0 1 9 (143326224058501) box27758_15_gram127 box27758_15_gram130
private theorem box27758_15_gram126_checked : box27758_15_gram126.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram125_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram126_run box27758_15_gram126_left_eq box27758_15_gram126_right_eq box27758_15_gram127_checked box27758_15_gram130_checked

private theorem box27758_15_gram131_run : box27758_15_gram125_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram125_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram125_right

private def box27758_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_right 0 0 1 9 (143326224058501) false).map Grid.toRows)
private def box27758_15_gram131_left : Option (Grid 12) := box27758_15_gram131_leftRows.map Grid.ofRows
private theorem box27758_15_gram131_left_eq : splitChild? row27758Orientation.signs box27758_15_gram125_right 0 0 1 9 (143326224058501) false = box27758_15_gram131_left := by decide +kernel

private def box27758_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram125_right 0 0 1 9 (143326224058501) true).map Grid.toRows)
private def box27758_15_gram131_right : Option (Grid 12) := box27758_15_gram131_rightRows.map Grid.ofRows
private theorem box27758_15_gram131_right_eq : splitChild? row27758Orientation.signs box27758_15_gram125_right 0 0 1 9 (143326224058501) true = box27758_15_gram131_right := by decide +kernel

private def box27758_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram131_left.bind (run row27758Orientation.signs 28 0xa185a184a154a460a45085baa085a084a841a450a064a061a1656094b5848091854165414031a49565946194849381934391509195419031))).map Grid.toRows)
private def box27758_15_gram132_run0 : Option (Grid 12) := box27758_15_gram132_run0Rows.map Grid.ofRows
private theorem box27758_15_gram132_run0_eq : (box27758_15_gram131_left.bind (run row27758Orientation.signs 28 0xa185a184a154a460a45085baa085a084a841a450a064a061a1656094b5848091854165414031a49565946194849381934391509195419031)) = box27758_15_gram132_run0 := by decide +kernel

private theorem box27758_15_gram132_run : box27758_15_gram131_left.bind (run row27758Orientation.signs 28 0xa185a184a154a460a45085baa085a084a841a450a064a061a1656094b5848091854165414031a49565946194849381934391509195419031) = box27758_15_gram132_run0 :=
  box27758_15_gram132_run0_eq

def box27758_15_gram132 : Tree 12 := .close 28 0xa185a184a154a460a45085baa085a084a841a450a064a061a1656094b5848091854165414031a49565946194849381934391509195419031
private theorem box27758_15_gram132_checked : box27758_15_gram132.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram132_run (by decide +kernel)

private def box27758_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram131_right.bind (run row27758Orientation.signs 18 0x85a686a5a861a84186418541a1658593659365415341a495639461948493819343919541))).map Grid.toRows)
private def box27758_15_gram133_run0 : Option (Grid 12) := box27758_15_gram133_run0Rows.map Grid.ofRows
private theorem box27758_15_gram133_run0_eq : (box27758_15_gram131_right.bind (run row27758Orientation.signs 18 0x85a686a5a861a84186418541a1658593659365415341a495639461948493819343919541)) = box27758_15_gram133_run0 := by decide +kernel

private theorem box27758_15_gram133_run : box27758_15_gram131_right.bind (run row27758Orientation.signs 18 0x85a686a5a861a84186418541a1658593659365415341a495639461948493819343919541) = box27758_15_gram133_run0 :=
  box27758_15_gram133_run0_eq

def box27758_15_gram133 : Tree 12 := .close 18 0x85a686a5a861a84186418541a1658593659365415341a495639461948493819343919541
private theorem box27758_15_gram133_checked : box27758_15_gram133.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram133_run (by decide +kernel)

def box27758_15_gram131 : Tree 12 := .split 0 0x0 1 9 (143326224058501) box27758_15_gram132 box27758_15_gram133
private theorem box27758_15_gram131_checked : box27758_15_gram131.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram125_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram131_run box27758_15_gram131_left_eq box27758_15_gram131_right_eq box27758_15_gram132_checked box27758_15_gram133_checked

def box27758_15_gram125 : Tree 12 := .split 2 0x53414391 4 6 (-88736687974564) box27758_15_gram126 box27758_15_gram131
private theorem box27758_15_gram125_checked : box27758_15_gram125.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram125_run box27758_15_gram125_left_eq box27758_15_gram125_right_eq box27758_15_gram126_checked box27758_15_gram131_checked

private def box27758_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram124_right.bind (run row27758Orientation.signs 32 0xa1657584657487648261762121807584826121806184408182618541504184902160864076206094618460844081849082307081408187418641803161948193809195419031))).map Grid.toRows)
private def box27758_15_gram134_run0 : Option (Grid 12) := box27758_15_gram134_run0Rows.map Grid.ofRows
private theorem box27758_15_gram134_run0_eq : (box27758_15_gram124_right.bind (run row27758Orientation.signs 32 0xa1657584657487648261762121807584826121806184408182618541504184902160864076206094618460844081849082307081408187418641803161948193809195419031)) = box27758_15_gram134_run0 := by decide +kernel

private def box27758_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram134_run0.bind (run row27758Orientation.signs 3 0xa16575846574))).map Grid.toRows)
private def box27758_15_gram134_run32 : Option (Grid 12) := box27758_15_gram134_run32Rows.map Grid.ofRows
private theorem box27758_15_gram134_run32_eq : (box27758_15_gram134_run0.bind (run row27758Orientation.signs 3 0xa16575846574)) = box27758_15_gram134_run32 := by decide +kernel

private theorem box27758_15_gram134_run : box27758_15_gram124_right.bind (run row27758Orientation.signs 35 0xa1657584657487648261762121807584826121806184408182618541504184902160864076206094618460844081849082307081408187418641803161948193809195419031) = box27758_15_gram134_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0xa1657584657487648261762121807584826121806184408182618541504184902160864076206094618460844081849082307081408187418641803161948193809195419031 box27758_15_gram134_run0_eq (box27758_15_gram134_run32_eq)

private def box27758_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram134_run32 0 0 4 6 (-88736687974564) false).map Grid.toRows)
private def box27758_15_gram134_left : Option (Grid 12) := box27758_15_gram134_leftRows.map Grid.ofRows
private theorem box27758_15_gram134_left_eq : splitChild? row27758Orientation.signs box27758_15_gram134_run32 0 0 4 6 (-88736687974564) false = box27758_15_gram134_left := by decide +kernel

private def box27758_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram134_run32 0 0 4 6 (-88736687974564) true).map Grid.toRows)
private def box27758_15_gram134_right : Option (Grid 12) := box27758_15_gram134_rightRows.map Grid.ofRows
private theorem box27758_15_gram134_right_eq : splitChild? row27758Orientation.signs box27758_15_gram134_run32 0 0 4 6 (-88736687974564) true = box27758_15_gram134_right := by decide +kernel

private def box27758_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram134_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084657497645081a8618261a061a4517621218085baa186a1657594b584618465749764a86182618641a82176212180a16575946194609465749764a26182612180))).map Grid.toRows)
private def box27758_15_gram135_run0 : Option (Grid 12) := box27758_15_gram135_run0Rows.map Grid.ofRows
private theorem box27758_15_gram135_run0_eq : (box27758_15_gram134_left.bind (run row27758Orientation.signs 32 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084657497645081a8618261a061a4517621218085baa186a1657594b584618465749764a86182618641a82176212180a16575946194609465749764a26182612180)) = box27758_15_gram135_run0 := by decide +kernel

private def box27758_15_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram135_run0.bind (run row27758Orientation.signs 20 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084))).map Grid.toRows)
private def box27758_15_gram135_run32 : Option (Grid 12) := box27758_15_gram135_run32Rows.map Grid.ofRows
private theorem box27758_15_gram135_run32_eq : (box27758_15_gram135_run0.bind (run row27758Orientation.signs 20 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084)) = box27758_15_gram135_run32 := by decide +kernel

private theorem box27758_15_gram135_run : box27758_15_gram134_left.bind (run row27758Orientation.signs 52 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084657497645081a8618261a061a4517621218085baa186a1657594b584618465749764a86182618641a82176212180a16575946194609465749764a26182612180) = box27758_15_gram135_run32 :=
  run_from_eq row27758Orientation.signs 32 20 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084657497645081a8618261a061a4517621218085baa186a1657594b584618465749764a86182618641a82176212180a16575946194609465749764a26182612180 box27758_15_gram135_run0_eq (box27758_15_gram135_run32_eq)

def box27758_15_gram135 : Tree 12 := .close 52 0x41a5a185a184a451a841a45085baa165a18465745081a84176212180a45085baa085a1657594a084657497645081a8618261a061a4517621218085baa186a1657594b584618465749764a86182618641a82176212180a16575946194609465749764a26182612180
private theorem box27758_15_gram135_checked : box27758_15_gram135.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram135_run (by decide +kernel)

private def box27758_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram134_right.bind (run row27758Orientation.signs 11 0x85a686a5a86186416541a821a165619461846574a261))).map Grid.toRows)
private def box27758_15_gram136_run0 : Option (Grid 12) := box27758_15_gram136_run0Rows.map Grid.ofRows
private theorem box27758_15_gram136_run0_eq : (box27758_15_gram134_right.bind (run row27758Orientation.signs 11 0x85a686a5a86186416541a821a165619461846574a261)) = box27758_15_gram136_run0 := by decide +kernel

private theorem box27758_15_gram136_run : box27758_15_gram134_right.bind (run row27758Orientation.signs 11 0x85a686a5a86186416541a821a165619461846574a261) = box27758_15_gram136_run0 :=
  box27758_15_gram136_run0_eq

def box27758_15_gram136 : Tree 12 := .close 11 0x85a686a5a86186416541a821a165619461846574a261
private theorem box27758_15_gram136_checked : box27758_15_gram136.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram136_run (by decide +kernel)

def box27758_15_gram134 : Tree 12 := .split 35 0xa1657584657487648261762121807584826121806184408182618541504184902160864076206094618460844081849082307081408187418641803161948193809195419031 4 6 (-88736687974564) box27758_15_gram135 box27758_15_gram136
private theorem box27758_15_gram134_checked : box27758_15_gram134.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram134_run box27758_15_gram134_left_eq box27758_15_gram134_right_eq box27758_15_gram135_checked box27758_15_gram136_checked

def box27758_15_gram124 : Tree 12 := .split 0 0x0 1 9 (152808028857206) box27758_15_gram125 box27758_15_gram134
private theorem box27758_15_gram124_checked : box27758_15_gram124.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram124_run box27758_15_gram124_left_eq box27758_15_gram124_right_eq box27758_15_gram125_checked box27758_15_gram134_checked

def box27758_15_gram106 : Tree 12 := .split 0 0x0 4 6 (-99733248854098) box27758_15_gram107 box27758_15_gram124
theorem box27758_15_gram106_checked : box27758_15_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram106_run box27758_15_gram106_left_eq box27758_15_gram106_right_eq box27758_15_gram107_checked box27758_15_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
