module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram169_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_1_gram223_run0 : Option (Grid 12) := box12112_1_gram223_run0Rows.map Grid.ofRows
private theorem box12112_1_gram223_run0_eq : (box12112_1_gram169_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130)) = box12112_1_gram223_run0 := by decide +kernel

private theorem box12112_1_gram223_run : box12112_1_gram169_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130) = box12112_1_gram223_run0 :=
  box12112_1_gram223_run0_eq

private def box12112_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram223_run0 0 0 3 6 (-38664483296847) false).map Grid.toRows)
private def box12112_1_gram223_left : Option (Grid 12) := box12112_1_gram223_leftRows.map Grid.ofRows
private theorem box12112_1_gram223_left_eq : splitChild? row12112Orientation.signs box12112_1_gram223_run0 0 0 3 6 (-38664483296847) false = box12112_1_gram223_left := by decide +kernel

private def box12112_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram223_run0 0 0 3 6 (-38664483296847) true).map Grid.toRows)
private def box12112_1_gram223_right : Option (Grid 12) := box12112_1_gram223_rightRows.map Grid.ofRows
private theorem box12112_1_gram223_right_eq : splitChild? row12112Orientation.signs box12112_1_gram223_run0 0 0 3 6 (-38664483296847) true = box12112_1_gram223_right := by decide +kernel

private def box12112_1_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram223_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032))).map Grid.toRows)
private def box12112_1_gram224_run0 : Option (Grid 12) := box12112_1_gram224_run0Rows.map Grid.ofRows
private theorem box12112_1_gram224_run0_eq : (box12112_1_gram223_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032)) = box12112_1_gram224_run0 := by decide +kernel

private theorem box12112_1_gram224_run : box12112_1_gram223_left.bind (run row12112Orientation.signs 6 0x513251207263506365326032) = box12112_1_gram224_run0 :=
  box12112_1_gram224_run0_eq

private def box12112_1_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram224_run0 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram224_left : Option (Grid 12) := box12112_1_gram224_leftRows.map Grid.ofRows
private theorem box12112_1_gram224_left_eq : splitChild? row12112Orientation.signs box12112_1_gram224_run0 0 0 2 8 (-61648127543458) false = box12112_1_gram224_left := by decide +kernel

private def box12112_1_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram224_run0 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram224_right : Option (Grid 12) := box12112_1_gram224_rightRows.map Grid.ofRows
private theorem box12112_1_gram224_right_eq : splitChild? row12112Orientation.signs box12112_1_gram224_run0 0 0 2 8 (-61648127543458) true = box12112_1_gram224_right := by decide +kernel

private def box12112_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram224_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_1_gram225_run0 : Option (Grid 12) := box12112_1_gram225_run0Rows.map Grid.ofRows
private theorem box12112_1_gram225_run0_eq : (box12112_1_gram224_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_1_gram225_run0 := by decide +kernel

private theorem box12112_1_gram225_run : box12112_1_gram224_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_1_gram225_run0 :=
  box12112_1_gram225_run0_eq

private def box12112_1_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram225_run0 0 0 3 6 (-62927215731579) false).map Grid.toRows)
private def box12112_1_gram225_left : Option (Grid 12) := box12112_1_gram225_leftRows.map Grid.ofRows
private theorem box12112_1_gram225_left_eq : splitChild? row12112Orientation.signs box12112_1_gram225_run0 0 0 3 6 (-62927215731579) false = box12112_1_gram225_left := by decide +kernel

private def box12112_1_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram225_run0 0 0 3 6 (-62927215731579) true).map Grid.toRows)
private def box12112_1_gram225_right : Option (Grid 12) := box12112_1_gram225_rightRows.map Grid.ofRows
private theorem box12112_1_gram225_right_eq : splitChild? row12112Orientation.signs box12112_1_gram225_run0 0 0 3 6 (-62927215731579) true = box12112_1_gram225_right := by decide +kernel

private def box12112_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram225_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532))).map Grid.toRows)
private def box12112_1_gram226_run0 : Option (Grid 12) := box12112_1_gram226_run0Rows.map Grid.ofRows
private theorem box12112_1_gram226_run0_eq : (box12112_1_gram225_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532)) = box12112_1_gram226_run0 := by decide +kernel

private theorem box12112_1_gram226_run : box12112_1_gram225_left.bind (run row12112Orientation.signs 12 0x986595826582956286526598829692858673956286326532) = box12112_1_gram226_run0 :=
  box12112_1_gram226_run0_eq

def box12112_1_gram226 : Tree 12 := .close 12 0x986595826582956286526598829692858673956286326532
private theorem box12112_1_gram226_checked : box12112_1_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram226_run (by decide +kernel)

private def box12112_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram225_right.bind (run row12112Orientation.signs 6 0x956270329062613260326130))).map Grid.toRows)
private def box12112_1_gram227_run0 : Option (Grid 12) := box12112_1_gram227_run0Rows.map Grid.ofRows
private theorem box12112_1_gram227_run0_eq : (box12112_1_gram225_right.bind (run row12112Orientation.signs 6 0x956270329062613260326130)) = box12112_1_gram227_run0 := by decide +kernel

private theorem box12112_1_gram227_run : box12112_1_gram225_right.bind (run row12112Orientation.signs 6 0x956270329062613260326130) = box12112_1_gram227_run0 :=
  box12112_1_gram227_run0_eq

private def box12112_1_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram227_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram227_left : Option (Grid 12) := box12112_1_gram227_leftRows.map Grid.ofRows
private theorem box12112_1_gram227_left_eq : splitChild? row12112Orientation.signs box12112_1_gram227_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram227_left := by decide +kernel

private def box12112_1_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram227_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram227_right : Option (Grid 12) := box12112_1_gram227_rightRows.map Grid.ofRows
private theorem box12112_1_gram227_right_eq : splitChild? row12112Orientation.signs box12112_1_gram227_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram227_right := by decide +kernel

private def box12112_1_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram227_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_1_gram228_run0 : Option (Grid 12) := box12112_1_gram228_run0Rows.map Grid.ofRows
private theorem box12112_1_gram228_run0_eq : (box12112_1_gram227_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_1_gram228_run0 := by decide +kernel

private theorem box12112_1_gram228_run : box12112_1_gram227_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_1_gram228_run0 :=
  box12112_1_gram228_run0_eq

def box12112_1_gram228 : Tree 12 := .close 3 0x829692858632
private theorem box12112_1_gram228_checked : box12112_1_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram228_run (by decide +kernel)

private def box12112_1_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram227_right.bind (run row12112Orientation.signs 28 0x8164648384918461869064806198918290829062869092869062869092869071869086526532703290719021728371835382918281328032))).map Grid.toRows)
private def box12112_1_gram229_run0 : Option (Grid 12) := box12112_1_gram229_run0Rows.map Grid.ofRows
private theorem box12112_1_gram229_run0_eq : (box12112_1_gram227_right.bind (run row12112Orientation.signs 28 0x8164648384918461869064806198918290829062869092869062869092869071869086526532703290719021728371835382918281328032)) = box12112_1_gram229_run0 := by decide +kernel

private theorem box12112_1_gram229_run : box12112_1_gram227_right.bind (run row12112Orientation.signs 28 0x8164648384918461869064806198918290829062869092869062869092869071869086526532703290719021728371835382918281328032) = box12112_1_gram229_run0 :=
  box12112_1_gram229_run0_eq

def box12112_1_gram229 : Tree 12 := .close 28 0x8164648384918461869064806198918290829062869092869062869092869071869086526532703290719021728371835382918281328032
private theorem box12112_1_gram229_checked : box12112_1_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram229_run (by decide +kernel)

def box12112_1_gram227 : Tree 12 := .split 6 0x956270329062613260326130 2 8 (-85399659460456) box12112_1_gram228 box12112_1_gram229
private theorem box12112_1_gram227_checked : box12112_1_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram227_run box12112_1_gram227_left_eq box12112_1_gram227_right_eq box12112_1_gram228_checked box12112_1_gram229_checked

def box12112_1_gram225 : Tree 12 := .split 3 0x927172838632 3 6 (-62927215731579) box12112_1_gram226 box12112_1_gram227
private theorem box12112_1_gram225_checked : box12112_1_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram225_run box12112_1_gram225_left_eq box12112_1_gram225_right_eq box12112_1_gram226_checked box12112_1_gram227_checked

private def box12112_1_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram224_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132))).map Grid.toRows)
private def box12112_1_gram230_run0 : Option (Grid 12) := box12112_1_gram230_run0Rows.map Grid.ofRows
private theorem box12112_1_gram230_run0_eq : (box12112_1_gram224_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132)) = box12112_1_gram230_run0 := by decide +kernel

private theorem box12112_1_gram230_run : box12112_1_gram224_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132) = box12112_1_gram230_run0 :=
  box12112_1_gram230_run0_eq

def box12112_1_gram230 : Tree 12 := .close 10 0x4320439842859375957175218421428572838132
private theorem box12112_1_gram230_checked : box12112_1_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram230_run (by decide +kernel)

def box12112_1_gram224 : Tree 12 := .split 6 0x513251207263506365326032 2 8 (-61648127543458) box12112_1_gram225 box12112_1_gram230
private theorem box12112_1_gram224_checked : box12112_1_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram224_run box12112_1_gram224_left_eq box12112_1_gram224_right_eq box12112_1_gram225_checked box12112_1_gram230_checked

private def box12112_1_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram223_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_1_gram231_run0 : Option (Grid 12) := box12112_1_gram231_run0Rows.map Grid.ofRows
private theorem box12112_1_gram231_run0_eq : (box12112_1_gram223_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_1_gram231_run0 := by decide +kernel

private theorem box12112_1_gram231_run : box12112_1_gram223_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_1_gram231_run0 :=
  box12112_1_gram231_run0_eq

private def box12112_1_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram231_run0 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram231_left : Option (Grid 12) := box12112_1_gram231_leftRows.map Grid.ofRows
private theorem box12112_1_gram231_left_eq : splitChild? row12112Orientation.signs box12112_1_gram231_run0 0 0 2 8 (-61648127543458) false = box12112_1_gram231_left := by decide +kernel

private def box12112_1_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram231_run0 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram231_right : Option (Grid 12) := box12112_1_gram231_rightRows.map Grid.ofRows
private theorem box12112_1_gram231_right_eq : splitChild? row12112Orientation.signs box12112_1_gram231_run0 0 0 2 8 (-61648127543458) true = box12112_1_gram231_right := by decide +kernel

private def box12112_1_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram231_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_1_gram232_run0 : Option (Grid 12) := box12112_1_gram232_run0Rows.map Grid.ofRows
private theorem box12112_1_gram232_run0_eq : (box12112_1_gram231_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_1_gram232_run0 := by decide +kernel

private theorem box12112_1_gram232_run : box12112_1_gram231_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_1_gram232_run0 :=
  box12112_1_gram232_run0_eq

private def box12112_1_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram232_run0 0 0 3 6 (-14401750862115) false).map Grid.toRows)
private def box12112_1_gram232_left : Option (Grid 12) := box12112_1_gram232_leftRows.map Grid.ofRows
private theorem box12112_1_gram232_left_eq : splitChild? row12112Orientation.signs box12112_1_gram232_run0 0 0 3 6 (-14401750862115) false = box12112_1_gram232_left := by decide +kernel

private def box12112_1_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram232_run0 0 0 3 6 (-14401750862115) true).map Grid.toRows)
private def box12112_1_gram232_right : Option (Grid 12) := box12112_1_gram232_rightRows.map Grid.ofRows
private theorem box12112_1_gram232_right_eq : splitChild? row12112Orientation.signs box12112_1_gram232_run0 0 0 3 6 (-14401750862115) true = box12112_1_gram232_right := by decide +kernel

private def box12112_1_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram232_left.bind (run row12112Orientation.signs 3 0x936265326032))).map Grid.toRows)
private def box12112_1_gram233_run0 : Option (Grid 12) := box12112_1_gram233_run0Rows.map Grid.ofRows
private theorem box12112_1_gram233_run0_eq : (box12112_1_gram232_left.bind (run row12112Orientation.signs 3 0x936265326032)) = box12112_1_gram233_run0 := by decide +kernel

private theorem box12112_1_gram233_run : box12112_1_gram232_left.bind (run row12112Orientation.signs 3 0x936265326032) = box12112_1_gram233_run0 :=
  box12112_1_gram233_run0_eq

private def box12112_1_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram233_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram233_left : Option (Grid 12) := box12112_1_gram233_leftRows.map Grid.ofRows
private theorem box12112_1_gram233_left_eq : splitChild? row12112Orientation.signs box12112_1_gram233_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram233_left := by decide +kernel

private def box12112_1_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram233_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram233_right : Option (Grid 12) := box12112_1_gram233_rightRows.map Grid.ofRows
private theorem box12112_1_gram233_right_eq : splitChild? row12112Orientation.signs box12112_1_gram233_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram233_right := by decide +kernel

private def box12112_1_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram233_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132))).map Grid.toRows)
private def box12112_1_gram234_run0 : Option (Grid 12) := box12112_1_gram234_run0Rows.map Grid.ofRows
private theorem box12112_1_gram234_run0_eq : (box12112_1_gram233_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132)) = box12112_1_gram234_run0 := by decide +kernel

private theorem box12112_1_gram234_run : box12112_1_gram233_left.bind (run row12112Orientation.signs 10 0x9071902186927032927176837283918386328132) = box12112_1_gram234_run0 :=
  box12112_1_gram234_run0_eq

private def box12112_1_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram234_run0 0 0 3 6 (-26533117079481) false).map Grid.toRows)
private def box12112_1_gram234_left : Option (Grid 12) := box12112_1_gram234_leftRows.map Grid.ofRows
private theorem box12112_1_gram234_left_eq : splitChild? row12112Orientation.signs box12112_1_gram234_run0 0 0 3 6 (-26533117079481) false = box12112_1_gram234_left := by decide +kernel

private def box12112_1_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram234_run0 0 0 3 6 (-26533117079481) true).map Grid.toRows)
private def box12112_1_gram234_right : Option (Grid 12) := box12112_1_gram234_rightRows.map Grid.ofRows
private theorem box12112_1_gram234_right_eq : splitChild? row12112Orientation.signs box12112_1_gram234_run0 0 0 3 6 (-26533117079481) true = box12112_1_gram234_right := by decide +kernel

private def box12112_1_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram234_left.bind (run row12112Orientation.signs 8 0x98628652863265988296956286326532))).map Grid.toRows)
private def box12112_1_gram235_run0 : Option (Grid 12) := box12112_1_gram235_run0Rows.map Grid.ofRows
private theorem box12112_1_gram235_run0_eq : (box12112_1_gram234_left.bind (run row12112Orientation.signs 8 0x98628652863265988296956286326532)) = box12112_1_gram235_run0 := by decide +kernel

private theorem box12112_1_gram235_run : box12112_1_gram234_left.bind (run row12112Orientation.signs 8 0x98628652863265988296956286326532) = box12112_1_gram235_run0 :=
  box12112_1_gram235_run0_eq

def box12112_1_gram235 : Tree 12 := .close 8 0x98628652863265988296956286326532
private theorem box12112_1_gram235_checked : box12112_1_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram235_run (by decide +kernel)

private def box12112_1_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram234_right.bind (run row12112Orientation.signs 24 0x631061986098809691838163908293629052863281325032869082969286806395829071869090637063936260326130))).map Grid.toRows)
private def box12112_1_gram236_run0 : Option (Grid 12) := box12112_1_gram236_run0Rows.map Grid.ofRows
private theorem box12112_1_gram236_run0_eq : (box12112_1_gram234_right.bind (run row12112Orientation.signs 24 0x631061986098809691838163908293629052863281325032869082969286806395829071869090637063936260326130)) = box12112_1_gram236_run0 := by decide +kernel

private theorem box12112_1_gram236_run : box12112_1_gram234_right.bind (run row12112Orientation.signs 24 0x631061986098809691838163908293629052863281325032869082969286806395829071869090637063936260326130) = box12112_1_gram236_run0 :=
  box12112_1_gram236_run0_eq

def box12112_1_gram236 : Tree 12 := .close 24 0x631061986098809691838163908293629052863281325032869082969286806395829071869090637063936260326130
private theorem box12112_1_gram236_checked : box12112_1_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram236_run (by decide +kernel)

def box12112_1_gram234 : Tree 12 := .split 10 0x9071902186927032927176837283918386328132 3 6 (-26533117079481) box12112_1_gram235 box12112_1_gram236
private theorem box12112_1_gram234_checked : box12112_1_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram233_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram234_run box12112_1_gram234_left_eq box12112_1_gram234_right_eq box12112_1_gram235_checked box12112_1_gram236_checked

private def box12112_1_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram233_right.bind (run row12112Orientation.signs 9 0x632161306194648080638632918286528132))).map Grid.toRows)
private def box12112_1_gram237_run0 : Option (Grid 12) := box12112_1_gram237_run0Rows.map Grid.ofRows
private theorem box12112_1_gram237_run0_eq : (box12112_1_gram233_right.bind (run row12112Orientation.signs 9 0x632161306194648080638632918286528132)) = box12112_1_gram237_run0 := by decide +kernel

private theorem box12112_1_gram237_run : box12112_1_gram233_right.bind (run row12112Orientation.signs 9 0x632161306194648080638632918286528132) = box12112_1_gram237_run0 :=
  box12112_1_gram237_run0_eq

def box12112_1_gram237 : Tree 12 := .close 9 0x632161306194648080638632918286528132
private theorem box12112_1_gram237_checked : box12112_1_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram237_run (by decide +kernel)

def box12112_1_gram233 : Tree 12 := .split 3 0x936265326032 2 8 (-85399659460456) box12112_1_gram234 box12112_1_gram237
private theorem box12112_1_gram233_checked : box12112_1_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram233_run box12112_1_gram233_left_eq box12112_1_gram233_right_eq box12112_1_gram234_checked box12112_1_gram237_checked

private def box12112_1_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram232_right.bind (run row12112Orientation.signs 6 0x906393628652653260326130))).map Grid.toRows)
private def box12112_1_gram238_run0 : Option (Grid 12) := box12112_1_gram238_run0Rows.map Grid.ofRows
private theorem box12112_1_gram238_run0_eq : (box12112_1_gram232_right.bind (run row12112Orientation.signs 6 0x906393628652653260326130)) = box12112_1_gram238_run0 := by decide +kernel

private theorem box12112_1_gram238_run : box12112_1_gram232_right.bind (run row12112Orientation.signs 6 0x906393628652653260326130) = box12112_1_gram238_run0 :=
  box12112_1_gram238_run0_eq

private def box12112_1_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram238_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram238_left : Option (Grid 12) := box12112_1_gram238_leftRows.map Grid.ofRows
private theorem box12112_1_gram238_left_eq : splitChild? row12112Orientation.signs box12112_1_gram238_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram238_left := by decide +kernel

private def box12112_1_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram238_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram238_right : Option (Grid 12) := box12112_1_gram238_rightRows.map Grid.ofRows
private theorem box12112_1_gram238_right_eq : splitChild? row12112Orientation.signs box12112_1_gram238_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram238_right := by decide +kernel

private def box12112_1_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram238_left.bind (run row12112Orientation.signs 23 0x90717032728372637683869090717032726380638690768380638690907170327285752190217283918386328132))).map Grid.toRows)
private def box12112_1_gram239_run0 : Option (Grid 12) := box12112_1_gram239_run0Rows.map Grid.ofRows
private theorem box12112_1_gram239_run0_eq : (box12112_1_gram238_left.bind (run row12112Orientation.signs 23 0x90717032728372637683869090717032726380638690768380638690907170327285752190217283918386328132)) = box12112_1_gram239_run0 := by decide +kernel

private theorem box12112_1_gram239_run : box12112_1_gram238_left.bind (run row12112Orientation.signs 23 0x90717032728372637683869090717032726380638690768380638690907170327285752190217283918386328132) = box12112_1_gram239_run0 :=
  box12112_1_gram239_run0_eq

private def box12112_1_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram239_run0 0 0 3 6 (-2270384644749) false).map Grid.toRows)
private def box12112_1_gram239_left : Option (Grid 12) := box12112_1_gram239_leftRows.map Grid.ofRows
private theorem box12112_1_gram239_left_eq : splitChild? row12112Orientation.signs box12112_1_gram239_run0 0 0 3 6 (-2270384644749) false = box12112_1_gram239_left := by decide +kernel

private def box12112_1_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram239_run0 0 0 3 6 (-2270384644749) true).map Grid.toRows)
private def box12112_1_gram239_right : Option (Grid 12) := box12112_1_gram239_rightRows.map Grid.ofRows
private theorem box12112_1_gram239_right_eq : splitChild? row12112Orientation.signs box12112_1_gram239_run0 0 0 3 6 (-2270384644749) true = box12112_1_gram239_right := by decide +kernel

private def box12112_1_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram239_left.bind (run row12112Orientation.signs 10 0x6194648080638690906380639362613260328690))).map Grid.toRows)
private def box12112_1_gram240_run0 : Option (Grid 12) := box12112_1_gram240_run0Rows.map Grid.ofRows
private theorem box12112_1_gram240_run0_eq : (box12112_1_gram239_left.bind (run row12112Orientation.signs 10 0x6194648080638690906380639362613260328690)) = box12112_1_gram240_run0 := by decide +kernel

private theorem box12112_1_gram240_run : box12112_1_gram239_left.bind (run row12112Orientation.signs 10 0x6194648080638690906380639362613260328690) = box12112_1_gram240_run0 :=
  box12112_1_gram240_run0_eq

def box12112_1_gram240 : Tree 12 := .close 10 0x6194648080638690906380639362613260328690
private theorem box12112_1_gram240_checked : box12112_1_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram240_run (by decide +kernel)

private def box12112_1_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063869090638063936260328690))).map Grid.toRows)
private def box12112_1_gram241_run0 : Option (Grid 12) := box12112_1_gram241_run0Rows.map Grid.ofRows
private theorem box12112_1_gram241_run0_eq : (box12112_1_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063869090638063936260328690)) = box12112_1_gram241_run0 := by decide +kernel

private theorem box12112_1_gram241_run : box12112_1_gram239_right.bind (run row12112Orientation.signs 10 0x6321619464808063869090638063936260328690) = box12112_1_gram241_run0 :=
  box12112_1_gram241_run0_eq

def box12112_1_gram241 : Tree 12 := .close 10 0x6321619464808063869090638063936260328690
private theorem box12112_1_gram241_checked : box12112_1_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram241_run (by decide +kernel)

def box12112_1_gram239 : Tree 12 := .split 23 0x90717032728372637683869090717032726380638690768380638690907170327285752190217283918386328132 3 6 (-2270384644749) box12112_1_gram240 box12112_1_gram241
private theorem box12112_1_gram239_checked : box12112_1_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram238_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram239_run box12112_1_gram239_left_eq box12112_1_gram239_right_eq box12112_1_gram240_checked box12112_1_gram241_checked

private def box12112_1_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram238_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132))).map Grid.toRows)
private def box12112_1_gram242_run0 : Option (Grid 12) := box12112_1_gram242_run0Rows.map Grid.ofRows
private theorem box12112_1_gram242_run0_eq : (box12112_1_gram238_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132)) = box12112_1_gram242_run0 := by decide +kernel

private theorem box12112_1_gram242_run : box12112_1_gram238_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132) = box12112_1_gram242_run0 :=
  box12112_1_gram242_run0_eq

def box12112_1_gram242 : Tree 12 := .close 8 0x63216194918264808063863286528132
private theorem box12112_1_gram242_checked : box12112_1_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram242_run (by decide +kernel)

def box12112_1_gram238 : Tree 12 := .split 6 0x906393628652653260326130 2 8 (-85399659460456) box12112_1_gram239 box12112_1_gram242
private theorem box12112_1_gram238_checked : box12112_1_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram232_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram238_run box12112_1_gram238_left_eq box12112_1_gram238_right_eq box12112_1_gram239_checked box12112_1_gram242_checked

def box12112_1_gram232 : Tree 12 := .split 2 0x92717283 3 6 (-14401750862115) box12112_1_gram233 box12112_1_gram238
private theorem box12112_1_gram232_checked : box12112_1_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram232_run box12112_1_gram232_left_eq box12112_1_gram232_right_eq box12112_1_gram233_checked box12112_1_gram238_checked

private def box12112_1_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram231_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_1_gram243_run0 : Option (Grid 12) := box12112_1_gram243_run0Rows.map Grid.ofRows
private theorem box12112_1_gram243_run0_eq : (box12112_1_gram231_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_1_gram243_run0 := by decide +kernel

private theorem box12112_1_gram243_run : box12112_1_gram231_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_1_gram243_run0 :=
  box12112_1_gram243_run0_eq

def box12112_1_gram243 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_1_gram243_checked : box12112_1_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram243_run (by decide +kernel)

def box12112_1_gram231 : Tree 12 := .split 4 0x5132512050636032 2 8 (-61648127543458) box12112_1_gram232 box12112_1_gram243
private theorem box12112_1_gram231_checked : box12112_1_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram231_run box12112_1_gram231_left_eq box12112_1_gram231_right_eq box12112_1_gram232_checked box12112_1_gram243_checked

def box12112_1_gram223 : Tree 12 := .split 12 0x321021304210321021303210213032102130321072302130 3 6 (-38664483296847) box12112_1_gram224 box12112_1_gram231
theorem box12112_1_gram223_checked : box12112_1_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram223_run box12112_1_gram223_left_eq box12112_1_gram223_right_eq box12112_1_gram224_checked box12112_1_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
