module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

/-! # Gram checks for row 27516 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram18_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_14_gram58_run0 : Option (Grid 12) := box27516_14_gram58_run0Rows.map Grid.ofRows
private theorem box27516_14_gram58_run0_eq : (box27516_14_gram18_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_14_gram58_run0 := by decide +kernel

private theorem box27516_14_gram58_run : box27516_14_gram18_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_14_gram58_run0 :=
  box27516_14_gram58_run0_eq

private def box27516_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram58_run0 0 0 5 9 (-66839662210110) false).map Grid.toRows)
private def box27516_14_gram58_left : Option (Grid 12) := box27516_14_gram58_leftRows.map Grid.ofRows
private theorem box27516_14_gram58_left_eq : splitChild? row27516Orientation.signs box27516_14_gram58_run0 0 0 5 9 (-66839662210110) false = box27516_14_gram58_left := by decide +kernel

private def box27516_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram58_run0 0 0 5 9 (-66839662210110) true).map Grid.toRows)
private def box27516_14_gram58_right : Option (Grid 12) := box27516_14_gram58_rightRows.map Grid.ofRows
private theorem box27516_14_gram58_right_eq : splitChild? row27516Orientation.signs box27516_14_gram58_run0 0 0 5 9 (-66839662210110) true = box27516_14_gram58_right := by decide +kernel

private def box27516_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram58_left.bind (run row27516Orientation.signs 3 0xb19561949153))).map Grid.toRows)
private def box27516_14_gram59_run0 : Option (Grid 12) := box27516_14_gram59_run0Rows.map Grid.ofRows
private theorem box27516_14_gram59_run0_eq : (box27516_14_gram58_left.bind (run row27516Orientation.signs 3 0xb19561949153)) = box27516_14_gram59_run0 := by decide +kernel

private theorem box27516_14_gram59_run : box27516_14_gram58_left.bind (run row27516Orientation.signs 3 0xb19561949153) = box27516_14_gram59_run0 :=
  box27516_14_gram59_run0_eq

private def box27516_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram59_run0 0 0 1 9 (151305120545396) false).map Grid.toRows)
private def box27516_14_gram59_left : Option (Grid 12) := box27516_14_gram59_leftRows.map Grid.ofRows
private theorem box27516_14_gram59_left_eq : splitChild? row27516Orientation.signs box27516_14_gram59_run0 0 0 1 9 (151305120545396) false = box27516_14_gram59_left := by decide +kernel

private def box27516_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram59_run0 0 0 1 9 (151305120545396) true).map Grid.toRows)
private def box27516_14_gram59_right : Option (Grid 12) := box27516_14_gram59_rightRows.map Grid.ofRows
private theorem box27516_14_gram59_right_eq : splitChild? row27516Orientation.signs box27516_14_gram59_run0 0 0 1 9 (151305120545396) true = box27516_14_gram59_right := by decide +kernel

private def box27516_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram59_left.bind (run row27516Orientation.signs 32 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b2616021219092b6b26192312190321092b665b1b261923121609230612032106094403160212160612060944381534140316021216052106394609481935491439150919031))).map Grid.toRows)
private def box27516_14_gram60_run0 : Option (Grid 12) := box27516_14_gram60_run0Rows.map Grid.ofRows
private theorem box27516_14_gram60_run0_eq : (box27516_14_gram59_left.bind (run row27516Orientation.signs 32 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b2616021219092b6b26192312190321092b665b1b261923121609230612032106094403160212160612060944381534140316021216052106394609481935491439150919031)) = box27516_14_gram60_run0 := by decide +kernel

private def box27516_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram60_run0.bind (run row27516Orientation.signs 21 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b26160212190))).map Grid.toRows)
private def box27516_14_gram60_run32 : Option (Grid 12) := box27516_14_gram60_run32Rows.map Grid.ofRows
private theorem box27516_14_gram60_run32_eq : (box27516_14_gram60_run0.bind (run row27516Orientation.signs 21 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b26160212190)) = box27516_14_gram60_run32 := by decide +kernel

private theorem box27516_14_gram60_run : box27516_14_gram59_left.bind (run row27516Orientation.signs 53 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b2616021219092b6b26192312190321092b665b1b261923121609230612032106094403160212160612060944381534140316021216052106394609481935491439150919031) = box27516_14_gram60_run32 :=
  run_from_eq row27516Orientation.signs 32 21 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b2616021219092b6b26192312190321092b665b1b261923121609230612032106094403160212160612060944381534140316021216052106394609481935491439150919031 box27516_14_gram60_run0_eq (box27516_14_gram60_run32_eq)

def box27516_14_gram60 : Tree 12 := .close 53 0xb29552b395b2b261926152619631923163212130321065b33261632121606310321032b1b2616021219092b6b26192312190321092b665b1b261923121609230612032106094403160212160612060944381534140316021216052106394609481935491439150919031
private theorem box27516_14_gram60_checked : box27516_14_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram60_run (by decide +kernel)

private def box27516_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram59_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_14_gram61_run0 : Option (Grid 12) := box27516_14_gram61_run0Rows.map Grid.ofRows
private theorem box27516_14_gram61_run0_eq : (box27516_14_gram59_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_14_gram61_run0 := by decide +kernel

private theorem box27516_14_gram61_run : box27516_14_gram59_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_14_gram61_run0 :=
  box27516_14_gram61_run0_eq

def box27516_14_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_14_gram61_checked : box27516_14_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram61_run (by decide +kernel)

def box27516_14_gram59 : Tree 12 := .split 3 0xb19561949153 1 9 (151305120545396) box27516_14_gram60 box27516_14_gram61
private theorem box27516_14_gram59_checked : box27516_14_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram59_run box27516_14_gram59_left_eq box27516_14_gram59_right_eq box27516_14_gram60_checked box27516_14_gram61_checked

private theorem box27516_14_gram62_run : box27516_14_gram58_right.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram58_right :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram58_right

private def box27516_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram58_right 0 0 1 9 (165605201441165) false).map Grid.toRows)
private def box27516_14_gram62_left : Option (Grid 12) := box27516_14_gram62_leftRows.map Grid.ofRows
private theorem box27516_14_gram62_left_eq : splitChild? row27516Orientation.signs box27516_14_gram58_right 0 0 1 9 (165605201441165) false = box27516_14_gram62_left := by decide +kernel

private def box27516_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram58_right 0 0 1 9 (165605201441165) true).map Grid.toRows)
private def box27516_14_gram62_right : Option (Grid 12) := box27516_14_gram62_rightRows.map Grid.ofRows
private theorem box27516_14_gram62_right_eq : splitChild? row27516Orientation.signs box27516_14_gram58_right 0 0 1 9 (165605201441165) true = box27516_14_gram62_right := by decide +kernel

private def box27516_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram62_left.bind (run row27516Orientation.signs 11 0x70626021216076406094403143816194819343919031))).map Grid.toRows)
private def box27516_14_gram63_run0 : Option (Grid 12) := box27516_14_gram63_run0Rows.map Grid.ofRows
private theorem box27516_14_gram63_run0_eq : (box27516_14_gram62_left.bind (run row27516Orientation.signs 11 0x70626021216076406094403143816194819343919031)) = box27516_14_gram63_run0 := by decide +kernel

private theorem box27516_14_gram63_run : box27516_14_gram62_left.bind (run row27516Orientation.signs 11 0x70626021216076406094403143816194819343919031) = box27516_14_gram63_run0 :=
  box27516_14_gram63_run0_eq

private def box27516_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram63_run0 0 0 5 9 (-47809012234410) false).map Grid.toRows)
private def box27516_14_gram63_left : Option (Grid 12) := box27516_14_gram63_leftRows.map Grid.ofRows
private theorem box27516_14_gram63_left_eq : splitChild? row27516Orientation.signs box27516_14_gram63_run0 0 0 5 9 (-47809012234410) false = box27516_14_gram63_left := by decide +kernel

private def box27516_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram63_run0 0 0 5 9 (-47809012234410) true).map Grid.toRows)
private def box27516_14_gram63_right : Option (Grid 12) := box27516_14_gram63_rightRows.map Grid.ofRows
private theorem box27516_14_gram63_right_eq : splitChild? row27516Orientation.signs box27516_14_gram63_run0 0 0 5 9 (-47809012234410) true = box27516_14_gram63_right := by decide +kernel

private def box27516_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram63_left.bind (run row27516Orientation.signs 4 0x3210216060212160))).map Grid.toRows)
private def box27516_14_gram64_run0 : Option (Grid 12) := box27516_14_gram64_run0Rows.map Grid.ofRows
private theorem box27516_14_gram64_run0_eq : (box27516_14_gram63_left.bind (run row27516Orientation.signs 4 0x3210216060212160)) = box27516_14_gram64_run0 := by decide +kernel

private theorem box27516_14_gram64_run : box27516_14_gram63_left.bind (run row27516Orientation.signs 4 0x3210216060212160) = box27516_14_gram64_run0 :=
  box27516_14_gram64_run0_eq

private def box27516_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram64_run0 0 0 1 9 (147516778932305) false).map Grid.toRows)
private def box27516_14_gram64_left : Option (Grid 12) := box27516_14_gram64_leftRows.map Grid.ofRows
private theorem box27516_14_gram64_left_eq : splitChild? row27516Orientation.signs box27516_14_gram64_run0 0 0 1 9 (147516778932305) false = box27516_14_gram64_left := by decide +kernel

private def box27516_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram64_run0 0 0 1 9 (147516778932305) true).map Grid.toRows)
private def box27516_14_gram64_right : Option (Grid 12) := box27516_14_gram64_rightRows.map Grid.ofRows
private theorem box27516_14_gram64_right_eq : splitChild? row27516Orientation.signs box27516_14_gram64_run0 0 0 1 9 (147516778932305) true = box27516_14_gram64_right := by decide +kernel

private def box27516_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram64_left.bind (run row27516Orientation.signs 21 0x306163416021213061203210326160312160631060212160639160212160612060944031639443919031))).map Grid.toRows)
private def box27516_14_gram65_run0 : Option (Grid 12) := box27516_14_gram65_run0Rows.map Grid.ofRows
private theorem box27516_14_gram65_run0_eq : (box27516_14_gram64_left.bind (run row27516Orientation.signs 21 0x306163416021213061203210326160312160631060212160639160212160612060944031639443919031)) = box27516_14_gram65_run0 := by decide +kernel

private theorem box27516_14_gram65_run : box27516_14_gram64_left.bind (run row27516Orientation.signs 21 0x306163416021213061203210326160312160631060212160639160212160612060944031639443919031) = box27516_14_gram65_run0 :=
  box27516_14_gram65_run0_eq

def box27516_14_gram65 : Tree 12 := .close 21 0x306163416021213061203210326160312160631060212160639160212160612060944031639443919031
private theorem box27516_14_gram65_checked : box27516_14_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram65_run (by decide +kernel)

private def box27516_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram64_right.bind (run row27516Orientation.signs 32 0x206360b263b1b2613261b06163416031632160212180823063206120b2103210609421b363b182b132b1b8914081b261b0318031827021608740b195b095639461946094849381938043439150919031))).map Grid.toRows)
private def box27516_14_gram66_run0 : Option (Grid 12) := box27516_14_gram66_run0Rows.map Grid.ofRows
private theorem box27516_14_gram66_run0_eq : (box27516_14_gram64_right.bind (run row27516Orientation.signs 32 0x206360b263b1b2613261b06163416031632160212180823063206120b2103210609421b363b182b132b1b8914081b261b0318031827021608740b195b095639461946094849381938043439150919031)) = box27516_14_gram66_run0 := by decide +kernel

private def box27516_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram66_run0.bind (run row27516Orientation.signs 8 0x206360b263b1b2613261b06163416031))).map Grid.toRows)
private def box27516_14_gram66_run32 : Option (Grid 12) := box27516_14_gram66_run32Rows.map Grid.ofRows
private theorem box27516_14_gram66_run32_eq : (box27516_14_gram66_run0.bind (run row27516Orientation.signs 8 0x206360b263b1b2613261b06163416031)) = box27516_14_gram66_run32 := by decide +kernel

private theorem box27516_14_gram66_run : box27516_14_gram64_right.bind (run row27516Orientation.signs 40 0x206360b263b1b2613261b06163416031632160212180823063206120b2103210609421b363b182b132b1b8914081b261b0318031827021608740b195b095639461946094849381938043439150919031) = box27516_14_gram66_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0x206360b263b1b2613261b06163416031632160212180823063206120b2103210609421b363b182b132b1b8914081b261b0318031827021608740b195b095639461946094849381938043439150919031 box27516_14_gram66_run0_eq (box27516_14_gram66_run32_eq)

def box27516_14_gram66 : Tree 12 := .close 40 0x206360b263b1b2613261b06163416031632160212180823063206120b2103210609421b363b182b132b1b8914081b261b0318031827021608740b195b095639461946094849381938043439150919031
private theorem box27516_14_gram66_checked : box27516_14_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram66_run (by decide +kernel)

def box27516_14_gram64 : Tree 12 := .split 4 0x3210216060212160 1 9 (147516778932305) box27516_14_gram65 box27516_14_gram66
private theorem box27516_14_gram64_checked : box27516_14_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram64_run box27516_14_gram64_left_eq box27516_14_gram64_right_eq box27516_14_gram65_checked box27516_14_gram66_checked

private theorem box27516_14_gram67_run : box27516_14_gram63_right.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram63_right :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram63_right

private def box27516_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram63_right 0 0 1 9 (147516778932305) false).map Grid.toRows)
private def box27516_14_gram67_left : Option (Grid 12) := box27516_14_gram67_leftRows.map Grid.ofRows
private theorem box27516_14_gram67_left_eq : splitChild? row27516Orientation.signs box27516_14_gram63_right 0 0 1 9 (147516778932305) false = box27516_14_gram67_left := by decide +kernel

private def box27516_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram63_right 0 0 1 9 (147516778932305) true).map Grid.toRows)
private def box27516_14_gram67_right : Option (Grid 12) := box27516_14_gram67_rightRows.map Grid.ofRows
private theorem box27516_14_gram67_right_eq : splitChild? row27516Orientation.signs box27516_14_gram63_right 0 0 1 9 (147516778932305) true = box27516_14_gram67_right := by decide +kernel

private def box27516_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram67_left.bind (run row27516Orientation.signs 23 0x30616341602121306120326160312160631032106021216063916021216061206094403160212160639443919031))).map Grid.toRows)
private def box27516_14_gram68_run0 : Option (Grid 12) := box27516_14_gram68_run0Rows.map Grid.ofRows
private theorem box27516_14_gram68_run0_eq : (box27516_14_gram67_left.bind (run row27516Orientation.signs 23 0x30616341602121306120326160312160631032106021216063916021216061206094403160212160639443919031)) = box27516_14_gram68_run0 := by decide +kernel

private theorem box27516_14_gram68_run : box27516_14_gram67_left.bind (run row27516Orientation.signs 23 0x30616341602121306120326160312160631032106021216063916021216061206094403160212160639443919031) = box27516_14_gram68_run0 :=
  box27516_14_gram68_run0_eq

def box27516_14_gram68 : Tree 12 := .close 23 0x30616341602121306120326160312160631032106021216063916021216061206094403160212160639443919031
private theorem box27516_14_gram68_checked : box27516_14_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram68_run (by decide +kernel)

private def box27516_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram67_right.bind (run row27516Orientation.signs 13 0x6120608186418490612060944081803184938193439180919031))).map Grid.toRows)
private def box27516_14_gram69_run0 : Option (Grid 12) := box27516_14_gram69_run0Rows.map Grid.ofRows
private theorem box27516_14_gram69_run0_eq : (box27516_14_gram67_right.bind (run row27516Orientation.signs 13 0x6120608186418490612060944081803184938193439180919031)) = box27516_14_gram69_run0 := by decide +kernel

private theorem box27516_14_gram69_run : box27516_14_gram67_right.bind (run row27516Orientation.signs 13 0x6120608186418490612060944081803184938193439180919031) = box27516_14_gram69_run0 :=
  box27516_14_gram69_run0_eq

def box27516_14_gram69 : Tree 12 := .close 13 0x6120608186418490612060944081803184938193439180919031
private theorem box27516_14_gram69_checked : box27516_14_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram69_run (by decide +kernel)

def box27516_14_gram67 : Tree 12 := .split 0 0x0 1 9 (147516778932305) box27516_14_gram68 box27516_14_gram69
private theorem box27516_14_gram67_checked : box27516_14_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram67_run box27516_14_gram67_left_eq box27516_14_gram67_right_eq box27516_14_gram68_checked box27516_14_gram69_checked

def box27516_14_gram63 : Tree 12 := .split 11 0x70626021216076406094403143816194819343919031 5 9 (-47809012234410) box27516_14_gram64 box27516_14_gram67
private theorem box27516_14_gram63_checked : box27516_14_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram63_run box27516_14_gram63_left_eq box27516_14_gram63_right_eq box27516_14_gram64_checked box27516_14_gram67_checked

private def box27516_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram62_right.bind (run row27516Orientation.signs 32 0x321032b621b6b195618495b163b1b261849021606120b21086b963b9b195639460948193915396b1b891408143519531b031803121605310b195b095619460948193804396b154914391809150919531))).map Grid.toRows)
private def box27516_14_gram70_run0 : Option (Grid 12) := box27516_14_gram70_run0Rows.map Grid.ofRows
private theorem box27516_14_gram70_run0_eq : (box27516_14_gram62_right.bind (run row27516Orientation.signs 32 0x321032b621b6b195618495b163b1b261849021606120b21086b963b9b195639460948193915396b1b891408143519531b031803121605310b195b095619460948193804396b154914391809150919531)) = box27516_14_gram70_run0 := by decide +kernel

private def box27516_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram70_run0.bind (run row27516Orientation.signs 8 0x321032b621b6b195618495b163b1b261))).map Grid.toRows)
private def box27516_14_gram70_run32 : Option (Grid 12) := box27516_14_gram70_run32Rows.map Grid.ofRows
private theorem box27516_14_gram70_run32_eq : (box27516_14_gram70_run0.bind (run row27516Orientation.signs 8 0x321032b621b6b195618495b163b1b261)) = box27516_14_gram70_run32 := by decide +kernel

private theorem box27516_14_gram70_run : box27516_14_gram62_right.bind (run row27516Orientation.signs 40 0x321032b621b6b195618495b163b1b261849021606120b21086b963b9b195639460948193915396b1b891408143519531b031803121605310b195b095619460948193804396b154914391809150919531) = box27516_14_gram70_run32 :=
  run_from_eq row27516Orientation.signs 32 8 0x321032b621b6b195618495b163b1b261849021606120b21086b963b9b195639460948193915396b1b891408143519531b031803121605310b195b095619460948193804396b154914391809150919531 box27516_14_gram70_run0_eq (box27516_14_gram70_run32_eq)

def box27516_14_gram70 : Tree 12 := .close 40 0x321032b621b6b195618495b163b1b261849021606120b21086b963b9b195639460948193915396b1b891408143519531b031803121605310b195b095619460948193804396b154914391809150919531
private theorem box27516_14_gram70_checked : box27516_14_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram70_run (by decide +kernel)

def box27516_14_gram62 : Tree 12 := .split 0 0x0 1 9 (165605201441165) box27516_14_gram63 box27516_14_gram70
private theorem box27516_14_gram62_checked : box27516_14_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram62_run box27516_14_gram62_left_eq box27516_14_gram62_right_eq box27516_14_gram63_checked box27516_14_gram70_checked

def box27516_14_gram58 : Tree 12 := .split 1 0x96b1 5 9 (-66839662210110) box27516_14_gram59 box27516_14_gram62
theorem box27516_14_gram58_checked : box27516_14_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram58_run box27516_14_gram58_left_eq box27516_14_gram58_right_eq box27516_14_gram59_checked box27516_14_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
