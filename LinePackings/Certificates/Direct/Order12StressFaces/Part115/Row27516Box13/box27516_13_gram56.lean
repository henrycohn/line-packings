module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram16_right.bind (run row27516Orientation.signs 2 0x438196b1))).map Grid.toRows)
private def box27516_13_gram56_run0 : Option (Grid 12) := box27516_13_gram56_run0Rows.map Grid.ofRows
private theorem box27516_13_gram56_run0_eq : (box27516_13_gram16_right.bind (run row27516Orientation.signs 2 0x438196b1)) = box27516_13_gram56_run0 := by decide +kernel

private theorem box27516_13_gram56_run : box27516_13_gram16_right.bind (run row27516Orientation.signs 2 0x438196b1) = box27516_13_gram56_run0 :=
  box27516_13_gram56_run0_eq

private def box27516_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram56_run0 0 0 5 9 (-66263431973854) false).map Grid.toRows)
private def box27516_13_gram56_left : Option (Grid 12) := box27516_13_gram56_leftRows.map Grid.ofRows
private theorem box27516_13_gram56_left_eq : splitChild? row27516Orientation.signs box27516_13_gram56_run0 0 0 5 9 (-66263431973854) false = box27516_13_gram56_left := by decide +kernel

private def box27516_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram56_run0 0 0 5 9 (-66263431973854) true).map Grid.toRows)
private def box27516_13_gram56_right : Option (Grid 12) := box27516_13_gram56_rightRows.map Grid.ofRows
private theorem box27516_13_gram56_right_eq : splitChild? row27516Orientation.signs box27516_13_gram56_run0 0 0 5 9 (-66263431973854) true = box27516_13_gram56_right := by decide +kernel

private def box27516_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram56_left.bind (run row27516Orientation.signs 3 0xb19561949153))).map Grid.toRows)
private def box27516_13_gram57_run0 : Option (Grid 12) := box27516_13_gram57_run0Rows.map Grid.ofRows
private theorem box27516_13_gram57_run0_eq : (box27516_13_gram56_left.bind (run row27516Orientation.signs 3 0xb19561949153)) = box27516_13_gram57_run0 := by decide +kernel

private theorem box27516_13_gram57_run : box27516_13_gram56_left.bind (run row27516Orientation.signs 3 0xb19561949153) = box27516_13_gram57_run0 :=
  box27516_13_gram57_run0_eq

private def box27516_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram57_run0 0 0 1 9 (151687488537507) false).map Grid.toRows)
private def box27516_13_gram57_left : Option (Grid 12) := box27516_13_gram57_leftRows.map Grid.ofRows
private theorem box27516_13_gram57_left_eq : splitChild? row27516Orientation.signs box27516_13_gram57_run0 0 0 1 9 (151687488537507) false = box27516_13_gram57_left := by decide +kernel

private def box27516_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram57_run0 0 0 1 9 (151687488537507) true).map Grid.toRows)
private def box27516_13_gram57_right : Option (Grid 12) := box27516_13_gram57_rightRows.map Grid.ofRows
private theorem box27516_13_gram57_right_eq : splitChild? row27516Orientation.signs box27516_13_gram57_run0 0 0 1 9 (151687488537507) true = box27516_13_gram57_right := by decide +kernel

private def box27516_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram57_left.bind (run row27516Orientation.signs 32 0x92b552b3b253b2615261326192312130321032612160631032b1b2616021219092b665b1b2619231216092306120321060944031602121606120639460944381403160212160521060948193439150919031))).map Grid.toRows)
private def box27516_13_gram58_run0 : Option (Grid 12) := box27516_13_gram58_run0Rows.map Grid.ofRows
private theorem box27516_13_gram58_run0_eq : (box27516_13_gram57_left.bind (run row27516Orientation.signs 32 0x92b552b3b253b2615261326192312130321032612160631032b1b2616021219092b665b1b2619231216092306120321060944031602121606120639460944381403160212160521060948193439150919031)) = box27516_13_gram58_run0 := by decide +kernel

private def box27516_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram58_run0.bind (run row27516Orientation.signs 9 0x92b552b3b253b26152613261923121303210))).map Grid.toRows)
private def box27516_13_gram58_run32 : Option (Grid 12) := box27516_13_gram58_run32Rows.map Grid.ofRows
private theorem box27516_13_gram58_run32_eq : (box27516_13_gram58_run0.bind (run row27516Orientation.signs 9 0x92b552b3b253b26152613261923121303210)) = box27516_13_gram58_run32 := by decide +kernel

private theorem box27516_13_gram58_run : box27516_13_gram57_left.bind (run row27516Orientation.signs 41 0x92b552b3b253b2615261326192312130321032612160631032b1b2616021219092b665b1b2619231216092306120321060944031602121606120639460944381403160212160521060948193439150919031) = box27516_13_gram58_run32 :=
  run_from_eq row27516Orientation.signs 32 9 0x92b552b3b253b2615261326192312130321032612160631032b1b2616021219092b665b1b2619231216092306120321060944031602121606120639460944381403160212160521060948193439150919031 box27516_13_gram58_run0_eq (box27516_13_gram58_run32_eq)

def box27516_13_gram58 : Tree 12 := .close 41 0x92b552b3b253b2615261326192312130321032612160631032b1b2616021219092b665b1b2619231216092306120321060944031602121606120639460944381403160212160521060948193439150919031
private theorem box27516_13_gram58_checked : box27516_13_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram58_run (by decide +kernel)

private def box27516_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram57_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_13_gram59_run0 : Option (Grid 12) := box27516_13_gram59_run0Rows.map Grid.ofRows
private theorem box27516_13_gram59_run0_eq : (box27516_13_gram57_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_13_gram59_run0 := by decide +kernel

private theorem box27516_13_gram59_run : box27516_13_gram57_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_13_gram59_run0 :=
  box27516_13_gram59_run0_eq

def box27516_13_gram59 : Tree 12 := .close 1 0x9051
private theorem box27516_13_gram59_checked : box27516_13_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram59_run (by decide +kernel)

def box27516_13_gram57 : Tree 12 := .split 3 0xb19561949153 1 9 (151687488537507) box27516_13_gram58 box27516_13_gram59
private theorem box27516_13_gram57_checked : box27516_13_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram57_run box27516_13_gram57_left_eq box27516_13_gram57_right_eq box27516_13_gram58_checked box27516_13_gram59_checked

private theorem box27516_13_gram60_run : box27516_13_gram56_right.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram56_right :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram56_right

private def box27516_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram56_right 0 0 1 9 (166093831398258) false).map Grid.toRows)
private def box27516_13_gram60_left : Option (Grid 12) := box27516_13_gram60_leftRows.map Grid.ofRows
private theorem box27516_13_gram60_left_eq : splitChild? row27516Orientation.signs box27516_13_gram56_right 0 0 1 9 (166093831398258) false = box27516_13_gram60_left := by decide +kernel

private def box27516_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram56_right 0 0 1 9 (166093831398258) true).map Grid.toRows)
private def box27516_13_gram60_right : Option (Grid 12) := box27516_13_gram60_rightRows.map Grid.ofRows
private theorem box27516_13_gram60_right_eq : splitChild? row27516Orientation.signs box27516_13_gram56_right 0 0 1 9 (166093831398258) true = box27516_13_gram60_right := by decide +kernel

private def box27516_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram60_left.bind (run row27516Orientation.signs 7 0x6094403143816194819343919031))).map Grid.toRows)
private def box27516_13_gram61_run0 : Option (Grid 12) := box27516_13_gram61_run0Rows.map Grid.ofRows
private theorem box27516_13_gram61_run0_eq : (box27516_13_gram60_left.bind (run row27516Orientation.signs 7 0x6094403143816194819343919031)) = box27516_13_gram61_run0 := by decide +kernel

private theorem box27516_13_gram61_run : box27516_13_gram60_left.bind (run row27516Orientation.signs 7 0x6094403143816194819343919031) = box27516_13_gram61_run0 :=
  box27516_13_gram61_run0_eq

private def box27516_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram61_run0 0 0 5 9 (-46972862038091) false).map Grid.toRows)
private def box27516_13_gram61_left : Option (Grid 12) := box27516_13_gram61_leftRows.map Grid.ofRows
private theorem box27516_13_gram61_left_eq : splitChild? row27516Orientation.signs box27516_13_gram61_run0 0 0 5 9 (-46972862038091) false = box27516_13_gram61_left := by decide +kernel

private def box27516_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram61_run0 0 0 5 9 (-46972862038091) true).map Grid.toRows)
private def box27516_13_gram61_right : Option (Grid 12) := box27516_13_gram61_rightRows.map Grid.ofRows
private theorem box27516_13_gram61_right_eq : splitChild? row27516Orientation.signs box27516_13_gram61_run0 0 0 5 9 (-46972862038091) true = box27516_13_gram61_right := by decide +kernel

private def box27516_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram61_left.bind (run row27516Orientation.signs 6 0x60212160b195859360212160))).map Grid.toRows)
private def box27516_13_gram62_run0 : Option (Grid 12) := box27516_13_gram62_run0Rows.map Grid.ofRows
private theorem box27516_13_gram62_run0_eq : (box27516_13_gram61_left.bind (run row27516Orientation.signs 6 0x60212160b195859360212160)) = box27516_13_gram62_run0 := by decide +kernel

private theorem box27516_13_gram62_run : box27516_13_gram61_left.bind (run row27516Orientation.signs 6 0x60212160b195859360212160) = box27516_13_gram62_run0 :=
  box27516_13_gram62_run0_eq

private def box27516_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram62_run0 0 0 1 9 (147771709491201) false).map Grid.toRows)
private def box27516_13_gram62_left : Option (Grid 12) := box27516_13_gram62_leftRows.map Grid.ofRows
private theorem box27516_13_gram62_left_eq : splitChild? row27516Orientation.signs box27516_13_gram62_run0 0 0 1 9 (147771709491201) false = box27516_13_gram62_left := by decide +kernel

private def box27516_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram62_run0 0 0 1 9 (147771709491201) true).map Grid.toRows)
private def box27516_13_gram62_right : Option (Grid 12) := box27516_13_gram62_rightRows.map Grid.ofRows
private theorem box27516_13_gram62_right_eq : splitChild? row27516Orientation.signs box27516_13_gram62_run0 0 0 1 9 (147771709491201) true = box27516_13_gram62_right := by decide +kernel

private def box27516_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram62_left.bind (run row27516Orientation.signs 32 0x521052b9509885a787a580937592b26192615261906196319231632160212130321075a865b3926132618790216097406310706265b16391874160212160764061206094803140316021216061206394719460948193804343919031))).map Grid.toRows)
private def box27516_13_gram63_run0 : Option (Grid 12) := box27516_13_gram63_run0Rows.map Grid.ofRows
private theorem box27516_13_gram63_run0_eq : (box27516_13_gram62_left.bind (run row27516Orientation.signs 32 0x521052b9509885a787a580937592b26192615261906196319231632160212130321075a865b3926132618790216097406310706265b16391874160212160764061206094803140316021216061206394719460948193804343919031)) = box27516_13_gram63_run0 := by decide +kernel

private def box27516_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram63_run0.bind (run row27516Orientation.signs 14 0x521052b9509885a787a580937592b261926152619061963192316321))).map Grid.toRows)
private def box27516_13_gram63_run32 : Option (Grid 12) := box27516_13_gram63_run32Rows.map Grid.ofRows
private theorem box27516_13_gram63_run32_eq : (box27516_13_gram63_run0.bind (run row27516Orientation.signs 14 0x521052b9509885a787a580937592b261926152619061963192316321)) = box27516_13_gram63_run32 := by decide +kernel

private theorem box27516_13_gram63_run : box27516_13_gram62_left.bind (run row27516Orientation.signs 46 0x521052b9509885a787a580937592b26192615261906196319231632160212130321075a865b3926132618790216097406310706265b16391874160212160764061206094803140316021216061206394719460948193804343919031) = box27516_13_gram63_run32 :=
  run_from_eq row27516Orientation.signs 32 14 0x521052b9509885a787a580937592b26192615261906196319231632160212130321075a865b3926132618790216097406310706265b16391874160212160764061206094803140316021216061206394719460948193804343919031 box27516_13_gram63_run0_eq (box27516_13_gram63_run32_eq)

def box27516_13_gram63 : Tree 12 := .close 46 0x521052b9509885a787a580937592b26192615261906196319231632160212130321075a865b3926132618790216097406310706265b16391874160212160764061206094803140316021216061206394719460948193804343919031
private theorem box27516_13_gram63_checked : box27516_13_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram63_run (by decide +kernel)

private def box27516_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram62_right.bind (run row27516Orientation.signs 22 0x30616341632160212130632061203210609432b14081b26180312160b1956194609484938193804343919031))).map Grid.toRows)
private def box27516_13_gram64_run0 : Option (Grid 12) := box27516_13_gram64_run0Rows.map Grid.ofRows
private theorem box27516_13_gram64_run0_eq : (box27516_13_gram62_right.bind (run row27516Orientation.signs 22 0x30616341632160212130632061203210609432b14081b26180312160b1956194609484938193804343919031)) = box27516_13_gram64_run0 := by decide +kernel

private theorem box27516_13_gram64_run : box27516_13_gram62_right.bind (run row27516Orientation.signs 22 0x30616341632160212130632061203210609432b14081b26180312160b1956194609484938193804343919031) = box27516_13_gram64_run0 :=
  box27516_13_gram64_run0_eq

def box27516_13_gram64 : Tree 12 := .close 22 0x30616341632160212130632061203210609432b14081b26180312160b1956194609484938193804343919031
private theorem box27516_13_gram64_checked : box27516_13_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram64_run (by decide +kernel)

def box27516_13_gram62 : Tree 12 := .split 6 0x60212160b195859360212160 1 9 (147771709491201) box27516_13_gram63 box27516_13_gram64
private theorem box27516_13_gram62_checked : box27516_13_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram62_run box27516_13_gram62_left_eq box27516_13_gram62_right_eq box27516_13_gram63_checked box27516_13_gram64_checked

private def box27516_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram61_right.bind (run row27516Orientation.signs 5 0x85b9b195859360212160))).map Grid.toRows)
private def box27516_13_gram65_run0 : Option (Grid 12) := box27516_13_gram65_run0Rows.map Grid.ofRows
private theorem box27516_13_gram65_run0_eq : (box27516_13_gram61_right.bind (run row27516Orientation.signs 5 0x85b9b195859360212160)) = box27516_13_gram65_run0 := by decide +kernel

private theorem box27516_13_gram65_run : box27516_13_gram61_right.bind (run row27516Orientation.signs 5 0x85b9b195859360212160) = box27516_13_gram65_run0 :=
  box27516_13_gram65_run0_eq

private def box27516_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram65_run0 0 0 1 9 (147771709491201) false).map Grid.toRows)
private def box27516_13_gram65_left : Option (Grid 12) := box27516_13_gram65_leftRows.map Grid.ofRows
private theorem box27516_13_gram65_left_eq : splitChild? row27516Orientation.signs box27516_13_gram65_run0 0 0 1 9 (147771709491201) false = box27516_13_gram65_left := by decide +kernel

private def box27516_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram65_run0 0 0 1 9 (147771709491201) true).map Grid.toRows)
private def box27516_13_gram65_right : Option (Grid 12) := box27516_13_gram65_rightRows.map Grid.ofRows
private theorem box27516_13_gram65_right_eq : splitChild? row27516Orientation.signs box27516_13_gram65_run0 0 0 1 9 (147771709491201) true = box27516_13_gram65_right := by decide +kernel

private def box27516_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram65_left.bind (run row27516Orientation.signs 32 0x927552b3b26192615261963192312130321075a885a787a532618790759021609740631075a892b6706265b163918741602187907190216097407640612060947062809180314031602121607640612063946094819343919031))).map Grid.toRows)
private def box27516_13_gram66_run0 : Option (Grid 12) := box27516_13_gram66_run0Rows.map Grid.ofRows
private theorem box27516_13_gram66_run0_eq : (box27516_13_gram65_left.bind (run row27516Orientation.signs 32 0x927552b3b26192615261963192312130321075a885a787a532618790759021609740631075a892b6706265b163918741602187907190216097407640612060947062809180314031602121607640612063946094819343919031)) = box27516_13_gram66_run0 := by decide +kernel

private def box27516_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram66_run0.bind (run row27516Orientation.signs 13 0x927552b3b26192615261963192312130321075a885a787a53261))).map Grid.toRows)
private def box27516_13_gram66_run32 : Option (Grid 12) := box27516_13_gram66_run32Rows.map Grid.ofRows
private theorem box27516_13_gram66_run32_eq : (box27516_13_gram66_run0.bind (run row27516Orientation.signs 13 0x927552b3b26192615261963192312130321075a885a787a53261)) = box27516_13_gram66_run32 := by decide +kernel

private theorem box27516_13_gram66_run : box27516_13_gram65_left.bind (run row27516Orientation.signs 45 0x927552b3b26192615261963192312130321075a885a787a532618790759021609740631075a892b6706265b163918741602187907190216097407640612060947062809180314031602121607640612063946094819343919031) = box27516_13_gram66_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x927552b3b26192615261963192312130321075a885a787a532618790759021609740631075a892b6706265b163918741602187907190216097407640612060947062809180314031602121607640612063946094819343919031 box27516_13_gram66_run0_eq (box27516_13_gram66_run32_eq)

def box27516_13_gram66 : Tree 12 := .close 45 0x927552b3b26192615261963192312130321075a885a787a532618790759021609740631075a892b6706265b163918741602187907190216097407640612060947062809180314031602121607640612063946094819343919031
private theorem box27516_13_gram66_checked : box27516_13_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram66_run (by decide +kernel)

private def box27516_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram65_right.bind (run row27516Orientation.signs 22 0x1083806186416021849021808270874082306120321060947062408180317640609484938193439180919031))).map Grid.toRows)
private def box27516_13_gram67_run0 : Option (Grid 12) := box27516_13_gram67_run0Rows.map Grid.ofRows
private theorem box27516_13_gram67_run0_eq : (box27516_13_gram65_right.bind (run row27516Orientation.signs 22 0x1083806186416021849021808270874082306120321060947062408180317640609484938193439180919031)) = box27516_13_gram67_run0 := by decide +kernel

private theorem box27516_13_gram67_run : box27516_13_gram65_right.bind (run row27516Orientation.signs 22 0x1083806186416021849021808270874082306120321060947062408180317640609484938193439180919031) = box27516_13_gram67_run0 :=
  box27516_13_gram67_run0_eq

def box27516_13_gram67 : Tree 12 := .close 22 0x1083806186416021849021808270874082306120321060947062408180317640609484938193439180919031
private theorem box27516_13_gram67_checked : box27516_13_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram67_run (by decide +kernel)

def box27516_13_gram65 : Tree 12 := .split 5 0x85b9b195859360212160 1 9 (147771709491201) box27516_13_gram66 box27516_13_gram67
private theorem box27516_13_gram65_checked : box27516_13_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram65_run box27516_13_gram65_left_eq box27516_13_gram65_right_eq box27516_13_gram66_checked box27516_13_gram67_checked

def box27516_13_gram61 : Tree 12 := .split 7 0x6094403143816194819343919031 5 9 (-46972862038091) box27516_13_gram62 box27516_13_gram65
private theorem box27516_13_gram61_checked : box27516_13_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram61_run box27516_13_gram61_left_eq box27516_13_gram61_right_eq box27516_13_gram62_checked box27516_13_gram65_checked

private def box27516_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram60_right.bind (run row27516Orientation.signs 32 0x312032b621b6b19595b163b1b26121606120b21063b9b1956094915340819531b031803121605310b195b0956394619460948193804396b14391509195319031))).map Grid.toRows)
private def box27516_13_gram68_run0 : Option (Grid 12) := box27516_13_gram68_run0Rows.map Grid.ofRows
private theorem box27516_13_gram68_run0_eq : (box27516_13_gram60_right.bind (run row27516Orientation.signs 32 0x312032b621b6b19595b163b1b26121606120b21063b9b1956094915340819531b031803121605310b195b0956394619460948193804396b14391509195319031)) = box27516_13_gram68_run0 := by decide +kernel

private theorem box27516_13_gram68_run : box27516_13_gram60_right.bind (run row27516Orientation.signs 32 0x312032b621b6b19595b163b1b26121606120b21063b9b1956094915340819531b031803121605310b195b0956394619460948193804396b14391509195319031) = box27516_13_gram68_run0 :=
  box27516_13_gram68_run0_eq

def box27516_13_gram68 : Tree 12 := .close 32 0x312032b621b6b19595b163b1b26121606120b21063b9b1956094915340819531b031803121605310b195b0956394619460948193804396b14391509195319031
private theorem box27516_13_gram68_checked : box27516_13_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram68_run (by decide +kernel)

def box27516_13_gram60 : Tree 12 := .split 0 0x0 1 9 (166093831398258) box27516_13_gram61 box27516_13_gram68
private theorem box27516_13_gram60_checked : box27516_13_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram60_run box27516_13_gram60_left_eq box27516_13_gram60_right_eq box27516_13_gram61_checked box27516_13_gram68_checked

def box27516_13_gram56 : Tree 12 := .split 2 0x438196b1 5 9 (-66263431973854) box27516_13_gram57 box27516_13_gram60
theorem box27516_13_gram56_checked : box27516_13_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram56_run box27516_13_gram56_left_eq box27516_13_gram56_right_eq box27516_13_gram57_checked box27516_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
