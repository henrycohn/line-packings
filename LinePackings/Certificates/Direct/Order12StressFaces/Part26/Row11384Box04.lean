module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11384_4_start : Option (Grid 12) := box11384_4_startRows.map Grid.ofRows
private theorem box11384_4_start_eq : (some (angleStart row11384Pattern row11384Cuts (205265626766245, 205635062673177))) = box11384_4_start := by decide +kernel

private def box11384_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_start.bind (run row11384Orientation.signs 32 0x70814031213064b853b8b498b398a27632766183b083425398438143763253b8439891839843b39843989843814343983276b184984376324398984343813270))).map Grid.toRows)
private def box11384_4_gram0_run0 : Option (Grid 12) := box11384_4_gram0_run0Rows.map Grid.ofRows
private theorem box11384_4_gram0_run0_eq : (box11384_4_start.bind (run row11384Orientation.signs 32 0x70814031213064b853b8b498b398a27632766183b083425398438143763253b8439891839843b39843989843814343983276b184984376324398984343813270)) = box11384_4_gram0_run0 := by decide +kernel

private theorem box11384_4_gram0_run : box11384_4_start.bind (run row11384Orientation.signs 32 0x70814031213064b853b8b498b398a27632766183b083425398438143763253b8439891839843b39843989843814343983276b184984376324398984343813270) = box11384_4_gram0_run0 :=
  box11384_4_gram0_run0_eq

private def box11384_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram0_run0 0 0 0 5 (110160478862878) false).map Grid.toRows)
private def box11384_4_gram0_left : Option (Grid 12) := box11384_4_gram0_leftRows.map Grid.ofRows
private theorem box11384_4_gram0_left_eq : splitChild? row11384Orientation.signs box11384_4_gram0_run0 0 0 0 5 (110160478862878) false = box11384_4_gram0_left := by decide +kernel

private def box11384_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram0_run0 0 0 0 5 (110160478862878) true).map Grid.toRows)
private def box11384_4_gram0_right : Option (Grid 12) := box11384_4_gram0_rightRows.map Grid.ofRows
private theorem box11384_4_gram0_right_eq : splitChild? row11384Orientation.signs box11384_4_gram0_run0 0 0 0 5 (110160478862878) true = box11384_4_gram0_right := by decide +kernel

private def box11384_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram0_left.bind (run row11384Orientation.signs 1 0x5310))).map Grid.toRows)
private def box11384_4_gram1_run0 : Option (Grid 12) := box11384_4_gram1_run0Rows.map Grid.ofRows
private theorem box11384_4_gram1_run0_eq : (box11384_4_gram0_left.bind (run row11384Orientation.signs 1 0x5310)) = box11384_4_gram1_run0 := by decide +kernel

private theorem box11384_4_gram1_run : box11384_4_gram0_left.bind (run row11384Orientation.signs 1 0x5310) = box11384_4_gram1_run0 :=
  box11384_4_gram1_run0_eq

private def box11384_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram1_run0 0 0 3 5 (-122768796150176) false).map Grid.toRows)
private def box11384_4_gram1_left : Option (Grid 12) := box11384_4_gram1_leftRows.map Grid.ofRows
private theorem box11384_4_gram1_left_eq : splitChild? row11384Orientation.signs box11384_4_gram1_run0 0 0 3 5 (-122768796150176) false = box11384_4_gram1_left := by decide +kernel

private def box11384_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram1_run0 0 0 3 5 (-122768796150176) true).map Grid.toRows)
private def box11384_4_gram1_right : Option (Grid 12) := box11384_4_gram1_rightRows.map Grid.ofRows
private theorem box11384_4_gram1_right_eq : splitChild? row11384Orientation.signs box11384_4_gram1_run0 0 0 3 5 (-122768796150176) true = box11384_4_gram1_right := by decide +kernel

private def box11384_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram1_left.bind (run row11384Orientation.signs 32 0x986464939843964396326432324121304320421096ba92a7968764b3b463b6439243a9326432324140312130432087104210a376a27692438143645276326532703270813241403121304320321092a792548753425321539543))).map Grid.toRows)
private def box11384_4_gram2_run0 : Option (Grid 12) := box11384_4_gram2_run0Rows.map Grid.ofRows
private theorem box11384_4_gram2_run0_eq : (box11384_4_gram1_left.bind (run row11384Orientation.signs 32 0x986464939843964396326432324121304320421096ba92a7968764b3b463b6439243a9326432324140312130432087104210a376a27692438143645276326532703270813241403121304320321092a792548753425321539543)) = box11384_4_gram2_run0 := by decide +kernel

private def box11384_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram2_run0.bind (run row11384Orientation.signs 13 0x986464939843964396326432324121304320421096ba92a79687))).map Grid.toRows)
private def box11384_4_gram2_run32 : Option (Grid 12) := box11384_4_gram2_run32Rows.map Grid.ofRows
private theorem box11384_4_gram2_run32_eq : (box11384_4_gram2_run0.bind (run row11384Orientation.signs 13 0x986464939843964396326432324121304320421096ba92a79687)) = box11384_4_gram2_run32 := by decide +kernel

private theorem box11384_4_gram2_run : box11384_4_gram1_left.bind (run row11384Orientation.signs 45 0x986464939843964396326432324121304320421096ba92a7968764b3b463b6439243a9326432324140312130432087104210a376a27692438143645276326532703270813241403121304320321092a792548753425321539543) = box11384_4_gram2_run32 :=
  run_from_eq row11384Orientation.signs 32 13 0x986464939843964396326432324121304320421096ba92a7968764b3b463b6439243a9326432324140312130432087104210a376a27692438143645276326532703270813241403121304320321092a792548753425321539543 box11384_4_gram2_run0_eq (box11384_4_gram2_run32_eq)

def box11384_4_gram2 : Tree 12 := .close 45 0x986464939843964396326432324121304320421096ba92a7968764b3b463b6439243a9326432324140312130432087104210a376a27692438143645276326532703270813241403121304320321092a792548753425321539543
private theorem box11384_4_gram2_checked : box11384_4_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_4_gram2_run (by decide +kernel)

private def box11384_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram1_right.bind (run row11384Orientation.signs 26 0x96878796649396baa953b1722130b2a6a3763276a4b5b2a5768565b3b493a263a06392a7b6879687b785b385a375958365738753))).map Grid.toRows)
private def box11384_4_gram3_run0 : Option (Grid 12) := box11384_4_gram3_run0Rows.map Grid.ofRows
private theorem box11384_4_gram3_run0_eq : (box11384_4_gram1_right.bind (run row11384Orientation.signs 26 0x96878796649396baa953b1722130b2a6a3763276a4b5b2a5768565b3b493a263a06392a7b6879687b785b385a375958365738753)) = box11384_4_gram3_run0 := by decide +kernel

private theorem box11384_4_gram3_run : box11384_4_gram1_right.bind (run row11384Orientation.signs 26 0x96878796649396baa953b1722130b2a6a3763276a4b5b2a5768565b3b493a263a06392a7b6879687b785b385a375958365738753) = box11384_4_gram3_run0 :=
  box11384_4_gram3_run0_eq

private def box11384_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram3_run0 0 0 0 5 (64032709395394) false).map Grid.toRows)
private def box11384_4_gram3_left : Option (Grid 12) := box11384_4_gram3_leftRows.map Grid.ofRows
private theorem box11384_4_gram3_left_eq : splitChild? row11384Orientation.signs box11384_4_gram3_run0 0 0 0 5 (64032709395394) false = box11384_4_gram3_left := by decide +kernel

private def box11384_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_4_gram3_run0 0 0 0 5 (64032709395394) true).map Grid.toRows)
private def box11384_4_gram3_right : Option (Grid 12) := box11384_4_gram3_rightRows.map Grid.ofRows
private theorem box11384_4_gram3_right_eq : splitChild? row11384Orientation.signs box11384_4_gram3_run0 0 0 0 5 (64032709395394) true = box11384_4_gram3_right := by decide +kernel

private def box11384_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram3_left.bind (run row11384Orientation.signs 32 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b653914381436452615276326532a43270326032934160314031902121305320512042103210a4b961b8b498439891869876a37692549563926381637632613221303210615221505120))).map Grid.toRows)
private def box11384_4_gram4_run0 : Option (Grid 12) := box11384_4_gram4_run0Rows.map Grid.ofRows
private theorem box11384_4_gram4_run0_eq : (box11384_4_gram3_left.bind (run row11384Orientation.signs 32 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b653914381436452615276326532a43270326032934160314031902121305320512042103210a4b961b8b498439891869876a37692549563926381637632613221303210615221505120)) = box11384_4_gram4_run0 := by decide +kernel

private def box11384_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram4_run0.bind (run row11384Orientation.signs 30 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b6539143814364526152))).map Grid.toRows)
private def box11384_4_gram4_run32 : Option (Grid 12) := box11384_4_gram4_run32Rows.map Grid.ofRows
private theorem box11384_4_gram4_run32_eq : (box11384_4_gram4_run0.bind (run row11384Orientation.signs 30 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b6539143814364526152)) = box11384_4_gram4_run32 := by decide +kernel

private theorem box11384_4_gram4_run : box11384_4_gram3_left.bind (run row11384Orientation.signs 62 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b653914381436452615276326532a43270326032934160314031902121305320512042103210a4b961b8b498439891869876a37692549563926381637632613221303210615221505120) = box11384_4_gram4_run32 :=
  run_from_eq row11384Orientation.signs 32 30 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b653914381436452615276326532a43270326032934160314031902121305320512042103210a4b961b8b498439891869876a37692549563926381637632613221303210615221505120 box11384_4_gram4_run0_eq (box11384_4_gram4_run32_eq)

def box11384_4_gram4 : Tree 12 := .close 62 0x963232619341632121902130321061b890a7a09781967096b1869186987670859254a05490544293956392634263a9538753b653914381436452615276326532a43270326032934160314031902121305320512042103210a4b961b8b498439891869876a37692549563926381637632613221303210615221505120
private theorem box11384_4_gram4_checked : box11384_4_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_4_gram4_run (by decide +kernel)

private def box11384_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram3_right.bind (run row11384Orientation.signs 10 0x9341439691868163648064506130645260524250))).map Grid.toRows)
private def box11384_4_gram5_run0 : Option (Grid 12) := box11384_4_gram5_run0Rows.map Grid.ofRows
private theorem box11384_4_gram5_run0_eq : (box11384_4_gram3_right.bind (run row11384Orientation.signs 10 0x9341439691868163648064506130645260524250)) = box11384_4_gram5_run0 := by decide +kernel

private theorem box11384_4_gram5_run : box11384_4_gram3_right.bind (run row11384Orientation.signs 10 0x9341439691868163648064506130645260524250) = box11384_4_gram5_run0 :=
  box11384_4_gram5_run0_eq

def box11384_4_gram5 : Tree 12 := .close 10 0x9341439691868163648064506130645260524250
private theorem box11384_4_gram5_checked : box11384_4_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_4_gram5_run (by decide +kernel)

def box11384_4_gram3 : Tree 12 := .split 26 0x96878796649396baa953b1722130b2a6a3763276a4b5b2a5768565b3b493a263a06392a7b6879687b785b385a375958365738753 0 5 (64032709395394) box11384_4_gram4 box11384_4_gram5
private theorem box11384_4_gram3_checked : box11384_4_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_4_gram3_run box11384_4_gram3_left_eq box11384_4_gram3_right_eq box11384_4_gram4_checked box11384_4_gram5_checked

def box11384_4_gram1 : Tree 12 := .split 1 0x5310 3 5 (-122768796150176) box11384_4_gram2 box11384_4_gram3
private theorem box11384_4_gram1_checked : box11384_4_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_4_gram1_run box11384_4_gram1_left_eq box11384_4_gram1_right_eq box11384_4_gram2_checked box11384_4_gram3_checked

private def box11384_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram0_right.bind (run row11384Orientation.signs 32 0x9086905495839563906340639843506264526052657140316130431096ba60b8a9b790a7a987b687968770b5b785b085a075508465b34053a0626052658087505310))).map Grid.toRows)
private def box11384_4_gram6_run0 : Option (Grid 12) := box11384_4_gram6_run0Rows.map Grid.ofRows
private theorem box11384_4_gram6_run0_eq : (box11384_4_gram0_right.bind (run row11384Orientation.signs 32 0x9086905495839563906340639843506264526052657140316130431096ba60b8a9b790a7a987b687968770b5b785b085a075508465b34053a0626052658087505310)) = box11384_4_gram6_run0 := by decide +kernel

private def box11384_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_4_gram6_run0.bind (run row11384Orientation.signs 1 0x9086))).map Grid.toRows)
private def box11384_4_gram6_run32 : Option (Grid 12) := box11384_4_gram6_run32Rows.map Grid.ofRows
private theorem box11384_4_gram6_run32_eq : (box11384_4_gram6_run0.bind (run row11384Orientation.signs 1 0x9086)) = box11384_4_gram6_run32 := by decide +kernel

private theorem box11384_4_gram6_run : box11384_4_gram0_right.bind (run row11384Orientation.signs 33 0x9086905495839563906340639843506264526052657140316130431096ba60b8a9b790a7a987b687968770b5b785b085a075508465b34053a0626052658087505310) = box11384_4_gram6_run32 :=
  run_from_eq row11384Orientation.signs 32 1 0x9086905495839563906340639843506264526052657140316130431096ba60b8a9b790a7a987b687968770b5b785b085a075508465b34053a0626052658087505310 box11384_4_gram6_run0_eq (box11384_4_gram6_run32_eq)

def box11384_4_gram6 : Tree 12 := .close 33 0x9086905495839563906340639843506264526052657140316130431096ba60b8a9b790a7a987b687968770b5b785b085a075508465b34053a0626052658087505310
private theorem box11384_4_gram6_checked : box11384_4_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_4_gram6_run (by decide +kernel)

def box11384_4_gram0 : Tree 12 := .split 32 0x70814031213064b853b8b498b398a27632766183b083425398438143763253b8439891839843b39843989843814343983276b184984376324398984343813270 0 5 (110160478862878) box11384_4_gram1 box11384_4_gram6
private theorem box11384_4_gram0_checked : box11384_4_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_4_start = true :=
  Tree.checkToFrom_split_eq box11384_4_gram0_run box11384_4_gram0_left_eq box11384_4_gram0_right_eq box11384_4_gram1_checked box11384_4_gram6_checked

def box11384_4 : CoherenceTree 12 := .box box11384_4_gram0

theorem box11384_4_checked : box11384_4.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11384_4_gram0)
    box11384_4_start_eq box11384_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
