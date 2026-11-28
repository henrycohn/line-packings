module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box20212_12_start : Option (Grid 12) := box20212_12_startRows.map Grid.ofRows
private theorem box20212_12_start_eq : (some (angleStart row20212Pattern row20212Cuts (208590549928640, 208959985835573))) = box20212_12_start := by decide +kernel

private def box20212_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_start.bind (run row20212Orientation.signs 32 0x84534253854382434051432150213240214021308453425365926052405143215021324021402130425392434051432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321823021303210ba71214021303210))).map Grid.toRows)
private def box20212_12_gram0_run0 : Option (Grid 12) := box20212_12_gram0_run0Rows.map Grid.ofRows
private theorem box20212_12_gram0_run0_eq : (box20212_12_start.bind (run row20212Orientation.signs 32 0x84534253854382434051432150213240214021308453425365926052405143215021324021402130425392434051432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321823021303210ba71214021303210)) = box20212_12_gram0_run0 := by decide +kernel

private def box20212_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram0_run0.bind (run row20212Orientation.signs 28 0x8453425385438243405143215021324021402130845342536592605240514321502132402140213042539243405143215021324021402130))).map Grid.toRows)
private def box20212_12_gram0_run32 : Option (Grid 12) := box20212_12_gram0_run32Rows.map Grid.ofRows
private theorem box20212_12_gram0_run32_eq : (box20212_12_gram0_run0.bind (run row20212Orientation.signs 28 0x8453425385438243405143215021324021402130845342536592605240514321502132402140213042539243405143215021324021402130)) = box20212_12_gram0_run32 := by decide +kernel

private theorem box20212_12_gram0_run : box20212_12_start.bind (run row20212Orientation.signs 60 0x84534253854382434051432150213240214021308453425365926052405143215021324021402130425392434051432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321823021303210ba71214021303210) = box20212_12_gram0_run32 :=
  run_from_eq row20212Orientation.signs 32 28 0x84534253854382434051432150213240214021308453425365926052405143215021324021402130425392434051432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321823021303210ba71214021303210 box20212_12_gram0_run0_eq (box20212_12_gram0_run32_eq)

private def box20212_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram0_run32 0 0 5 6 (84807087289925) false).map Grid.toRows)
private def box20212_12_gram0_left : Option (Grid 12) := box20212_12_gram0_leftRows.map Grid.ofRows
private theorem box20212_12_gram0_left_eq : splitChild? row20212Orientation.signs box20212_12_gram0_run32 0 0 5 6 (84807087289925) false = box20212_12_gram0_left := by decide +kernel

private def box20212_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram0_run32 0 0 5 6 (84807087289925) true).map Grid.toRows)
private def box20212_12_gram0_right : Option (Grid 12) := box20212_12_gram0_rightRows.map Grid.ofRows
private theorem box20212_12_gram0_right_eq : splitChild? row20212Orientation.signs box20212_12_gram0_run32 0 0 5 6 (84807087289925) true = box20212_12_gram0_right := by decide +kernel

private theorem box20212_12_gram1_run : box20212_12_gram0_left.bind (run row20212Orientation.signs 0 0x0) = box20212_12_gram0_left :=
  run_from_zero row20212Orientation.signs 0 box20212_12_gram0_left

private def box20212_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram0_left 0 0 5 6 (56244689696126) false).map Grid.toRows)
private def box20212_12_gram1_left : Option (Grid 12) := box20212_12_gram1_leftRows.map Grid.ofRows
private theorem box20212_12_gram1_left_eq : splitChild? row20212Orientation.signs box20212_12_gram0_left 0 0 5 6 (56244689696126) false = box20212_12_gram1_left := by decide +kernel

private def box20212_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram0_left 0 0 5 6 (56244689696126) true).map Grid.toRows)
private def box20212_12_gram1_right : Option (Grid 12) := box20212_12_gram1_rightRows.map Grid.ofRows
private theorem box20212_12_gram1_right_eq : splitChild? row20212Orientation.signs box20212_12_gram0_left 0 0 5 6 (56244689696126) true = box20212_12_gram1_right := by decide +kernel

private def box20212_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram1_left.bind (run row20212Orientation.signs 1 0x9265))).map Grid.toRows)
private def box20212_12_gram2_run0 : Option (Grid 12) := box20212_12_gram2_run0Rows.map Grid.ofRows
private theorem box20212_12_gram2_run0_eq : (box20212_12_gram1_left.bind (run row20212Orientation.signs 1 0x9265)) = box20212_12_gram2_run0 := by decide +kernel

private theorem box20212_12_gram2_run : box20212_12_gram1_left.bind (run row20212Orientation.signs 1 0x9265) = box20212_12_gram2_run0 :=
  box20212_12_gram2_run0_eq

private def box20212_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram2_run0 0 0 1 2 (82922926280593) false).map Grid.toRows)
private def box20212_12_gram2_left : Option (Grid 12) := box20212_12_gram2_leftRows.map Grid.ofRows
private theorem box20212_12_gram2_left_eq : splitChild? row20212Orientation.signs box20212_12_gram2_run0 0 0 1 2 (82922926280593) false = box20212_12_gram2_left := by decide +kernel

private def box20212_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram2_run0 0 0 1 2 (82922926280593) true).map Grid.toRows)
private def box20212_12_gram2_right : Option (Grid 12) := box20212_12_gram2_rightRows.map Grid.ofRows
private theorem box20212_12_gram2_right_eq : splitChild? row20212Orientation.signs box20212_12_gram2_run0 0 0 1 2 (82922926280593) true = box20212_12_gram2_right := by decide +kernel

private def box20212_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram2_left.bind (run row20212Orientation.signs 32 0x946064306310639590656194609493549154905495626052904264329241502132402140632063988695935442538543914390436152605293424051532143215021))).map Grid.toRows)
private def box20212_12_gram3_run0 : Option (Grid 12) := box20212_12_gram3_run0Rows.map Grid.ofRows
private theorem box20212_12_gram3_run0_eq : (box20212_12_gram2_left.bind (run row20212Orientation.signs 32 0x946064306310639590656194609493549154905495626052904264329241502132402140632063988695935442538543914390436152605293424051532143215021)) = box20212_12_gram3_run0 := by decide +kernel

private def box20212_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram3_run0.bind (run row20212Orientation.signs 1 0x9460))).map Grid.toRows)
private def box20212_12_gram3_run32 : Option (Grid 12) := box20212_12_gram3_run32Rows.map Grid.ofRows
private theorem box20212_12_gram3_run32_eq : (box20212_12_gram3_run0.bind (run row20212Orientation.signs 1 0x9460)) = box20212_12_gram3_run32 := by decide +kernel

private theorem box20212_12_gram3_run : box20212_12_gram2_left.bind (run row20212Orientation.signs 33 0x946064306310639590656194609493549154905495626052904264329241502132402140632063988695935442538543914390436152605293424051532143215021) = box20212_12_gram3_run32 :=
  run_from_eq row20212Orientation.signs 32 1 0x946064306310639590656194609493549154905495626052904264329241502132402140632063988695935442538543914390436152605293424051532143215021 box20212_12_gram3_run0_eq (box20212_12_gram3_run32_eq)

def box20212_12_gram3 : Tree 12 := .close 33 0x946064306310639590656194609493549154905495626052904264329241502132402140632063988695935442538543914390436152605293424051532143215021
private theorem box20212_12_gram3_checked : box20212_12_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_12_gram3_run (by decide +kernel)

private def box20212_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021))).map Grid.toRows)
private def box20212_12_gram4_run0 : Option (Grid 12) := box20212_12_gram4_run0Rows.map Grid.ofRows
private theorem box20212_12_gram4_run0_eq : (box20212_12_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021)) = box20212_12_gram4_run0 := by decide +kernel

private theorem box20212_12_gram4_run : box20212_12_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021) = box20212_12_gram4_run0 :=
  box20212_12_gram4_run0_eq

private def box20212_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram4_run0 0 0 5 6 (41963490899227) false).map Grid.toRows)
private def box20212_12_gram4_left : Option (Grid 12) := box20212_12_gram4_leftRows.map Grid.ofRows
private theorem box20212_12_gram4_left_eq : splitChild? row20212Orientation.signs box20212_12_gram4_run0 0 0 5 6 (41963490899227) false = box20212_12_gram4_left := by decide +kernel

private def box20212_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram4_run0 0 0 5 6 (41963490899227) true).map Grid.toRows)
private def box20212_12_gram4_right : Option (Grid 12) := box20212_12_gram4_rightRows.map Grid.ofRows
private theorem box20212_12_gram4_right_eq : splitChild? row20212Orientation.signs box20212_12_gram4_run0 0 0 5 6 (41963490899227) true = box20212_12_gram4_right := by decide +kernel

private def box20212_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram4_left.bind (run row20212Orientation.signs 16 0x76b1b6a161946432632191a6639592656194b652645263526152a942b2519241))).map Grid.toRows)
private def box20212_12_gram5_run0 : Option (Grid 12) := box20212_12_gram5_run0Rows.map Grid.ofRows
private theorem box20212_12_gram5_run0_eq : (box20212_12_gram4_left.bind (run row20212Orientation.signs 16 0x76b1b6a161946432632191a6639592656194b652645263526152a942b2519241)) = box20212_12_gram5_run0 := by decide +kernel

private theorem box20212_12_gram5_run : box20212_12_gram4_left.bind (run row20212Orientation.signs 16 0x76b1b6a161946432632191a6639592656194b652645263526152a942b2519241) = box20212_12_gram5_run0 :=
  box20212_12_gram5_run0_eq

private def box20212_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram5_run0 0 0 1 2 (94982918425305) false).map Grid.toRows)
private def box20212_12_gram5_left : Option (Grid 12) := box20212_12_gram5_leftRows.map Grid.ofRows
private theorem box20212_12_gram5_left_eq : splitChild? row20212Orientation.signs box20212_12_gram5_run0 0 0 1 2 (94982918425305) false = box20212_12_gram5_left := by decide +kernel

private def box20212_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_12_gram5_run0 0 0 1 2 (94982918425305) true).map Grid.toRows)
private def box20212_12_gram5_right : Option (Grid 12) := box20212_12_gram5_rightRows.map Grid.ofRows
private theorem box20212_12_gram5_right_eq : splitChild? row20212Orientation.signs box20212_12_gram5_run0 0 0 1 2 (94982918425305) true = box20212_12_gram5_right := by decide +kernel

private def box20212_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram5_left.bind (run row20212Orientation.signs 32 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a9649164915471638543804395629062a942643276a1a261924190416321602184906194906261526052914290426432425160514051924163215321432150213210))).map Grid.toRows)
private def box20212_12_gram6_run0 : Option (Grid 12) := box20212_12_gram6_run0Rows.map Grid.ofRows
private theorem box20212_12_gram6_run0_eq : (box20212_12_gram5_left.bind (run row20212Orientation.signs 32 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a9649164915471638543804395629062a942643276a1a261924190416321602184906194906261526052914290426432425160514051924163215321432150213210)) = box20212_12_gram6_run0 := by decide +kernel

private def box20212_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram6_run0.bind (run row20212Orientation.signs 17 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a964))).map Grid.toRows)
private def box20212_12_gram6_run32 : Option (Grid 12) := box20212_12_gram6_run32Rows.map Grid.ofRows
private theorem box20212_12_gram6_run32_eq : (box20212_12_gram6_run0.bind (run row20212Orientation.signs 17 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a964)) = box20212_12_gram6_run32 := by decide +kernel

private theorem box20212_12_gram6_run : box20212_12_gram5_left.bind (run row20212Orientation.signs 49 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a9649164915471638543804395629062a942643276a1a261924190416321602184906194906261526052914290426432425160514051924163215321432150213210) = box20212_12_gram6_run32 :=
  run_from_eq row20212Orientation.signs 32 17 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a9649164915471638543804395629062a942643276a1a261924190416321602184906194906261526052914290426432425160514051924163215321432150213210 box20212_12_gram6_run0_eq (box20212_12_gram6_run32_eq)

def box20212_12_gram6 : Tree 12 := .close 49 0xb683b6738643b35276a1b2a1ba715361a2616321869063108695a19461946094a9649164915471638543804395629062a942643276a1a261924190416321602184906194906261526052914290426432425160514051924163215321432150213210
private theorem box20212_12_gram6_checked : box20212_12_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_12_gram6_run (by decide +kernel)

private def box20212_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram5_right.bind (run row20212Orientation.signs 32 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a2614251405192419041632153214321602150218490324021303210a29663959365906561946094935490549062615260529142643242514051632153214321502121303210))).map Grid.toRows)
private def box20212_12_gram7_run0 : Option (Grid 12) := box20212_12_gram7_run0Rows.map Grid.ofRows
private theorem box20212_12_gram7_run0_eq : (box20212_12_gram5_right.bind (run row20212Orientation.signs 32 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a2614251405192419041632153214321602150218490324021303210a29663959365906561946094935490549062615260529142643242514051632153214321502121303210)) = box20212_12_gram7_run0 := by decide +kernel

private def box20212_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram7_run0.bind (run row20212Orientation.signs 32 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a26142514051))).map Grid.toRows)
private def box20212_12_gram7_run32 : Option (Grid 12) := box20212_12_gram7_run32Rows.map Grid.ofRows
private theorem box20212_12_gram7_run32_eq : (box20212_12_gram7_run0.bind (run row20212Orientation.signs 32 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a26142514051)) = box20212_12_gram7_run32 := by decide +kernel

private def box20212_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram7_run32.bind (run row20212Orientation.signs 4 0xa17676b5b6957563))).map Grid.toRows)
private def box20212_12_gram7_run64 : Option (Grid 12) := box20212_12_gram7_run64Rows.map Grid.ofRows
private theorem box20212_12_gram7_run64_eq : (box20212_12_gram7_run32.bind (run row20212Orientation.signs 4 0xa17676b5b6957563)) = box20212_12_gram7_run64 := by decide +kernel

private theorem box20212_12_gram7_run : box20212_12_gram5_right.bind (run row20212Orientation.signs 68 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a2614251405192419041632153214321602150218490324021303210a29663959365906561946094935490549062615260529142643242514051632153214321502121303210) = box20212_12_gram7_run64 :=
  run_from_eq row20212Orientation.signs 32 36 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a2614251405192419041632153214321602150218490324021303210a29663959365906561946094935490549062615260529142643242514051632153214321502121303210 box20212_12_gram7_run0_eq (run_from_eq row20212Orientation.signs 32 4 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a26142514051 box20212_12_gram7_run32_eq (box20212_12_gram7_run64_eq))

def box20212_12_gram7 : Tree 12 := .close 68 0xa17676b5b695756371636152a142653276a17561a261425163215321b98032402130b065a19461946094a9647163804390626152b052a94265326432b6a176a1b2a1a2614251405192419041632153214321602150218490324021303210a29663959365906561946094935490549062615260529142643242514051632153214321502121303210
private theorem box20212_12_gram7_checked : box20212_12_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_12_gram7_run (by decide +kernel)

def box20212_12_gram5 : Tree 12 := .split 16 0x76b1b6a161946432632191a6639592656194b652645263526152a942b2519241 1 2 (94982918425305) box20212_12_gram6 box20212_12_gram7
private theorem box20212_12_gram5_checked : box20212_12_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_12_gram5_run box20212_12_gram5_left_eq box20212_12_gram5_right_eq box20212_12_gram6_checked box20212_12_gram7_checked

private def box20212_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram4_right.bind (run row20212Orientation.signs 10 0x2095926590659054956290626052924150212130))).map Grid.toRows)
private def box20212_12_gram8_run0 : Option (Grid 12) := box20212_12_gram8_run0Rows.map Grid.ofRows
private theorem box20212_12_gram8_run0_eq : (box20212_12_gram4_right.bind (run row20212Orientation.signs 10 0x2095926590659054956290626052924150212130)) = box20212_12_gram8_run0 := by decide +kernel

private theorem box20212_12_gram8_run : box20212_12_gram4_right.bind (run row20212Orientation.signs 10 0x2095926590659054956290626052924150212130) = box20212_12_gram8_run0 :=
  box20212_12_gram8_run0_eq

def box20212_12_gram8 : Tree 12 := .close 10 0x2095926590659054956290626052924150212130
private theorem box20212_12_gram8_checked : box20212_12_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_12_gram8_run (by decide +kernel)

def box20212_12_gram4 : Tree 12 := .split 14 0x91439342324042534051934153214321502121303240405143215021 5 6 (41963490899227) box20212_12_gram5 box20212_12_gram8
private theorem box20212_12_gram4_checked : box20212_12_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_12_gram4_run box20212_12_gram4_left_eq box20212_12_gram4_right_eq box20212_12_gram5_checked box20212_12_gram8_checked

def box20212_12_gram2 : Tree 12 := .split 1 0x9265 1 2 (82922926280593) box20212_12_gram3 box20212_12_gram4
private theorem box20212_12_gram2_checked : box20212_12_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_12_gram2_run box20212_12_gram2_left_eq box20212_12_gram2_right_eq box20212_12_gram3_checked box20212_12_gram4_checked

private def box20212_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265))).map Grid.toRows)
private def box20212_12_gram9_run0 : Option (Grid 12) := box20212_12_gram9_run0Rows.map Grid.ofRows
private theorem box20212_12_gram9_run0_eq : (box20212_12_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265)) = box20212_12_gram9_run0 := by decide +kernel

private theorem box20212_12_gram9_run : box20212_12_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265) = box20212_12_gram9_run0 :=
  box20212_12_gram9_run0_eq

def box20212_12_gram9 : Tree 12 := .close 6 0x956292412194914393429265
private theorem box20212_12_gram9_checked : box20212_12_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_12_gram9_run (by decide +kernel)

def box20212_12_gram1 : Tree 12 := .split 0 0x0 5 6 (56244689696126) box20212_12_gram2 box20212_12_gram9
private theorem box20212_12_gram1_checked : box20212_12_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_12_gram1_run box20212_12_gram1_left_eq box20212_12_gram1_right_eq box20212_12_gram2_checked box20212_12_gram9_checked

private def box20212_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_12_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320))).map Grid.toRows)
private def box20212_12_gram10_run0 : Option (Grid 12) := box20212_12_gram10_run0Rows.map Grid.ofRows
private theorem box20212_12_gram10_run0_eq : (box20212_12_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320)) = box20212_12_gram10_run0 := by decide +kernel

private theorem box20212_12_gram10_run : box20212_12_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320) = box20212_12_gram10_run0 :=
  box20212_12_gram10_run0_eq

def box20212_12_gram10 : Tree 12 := .close 13 0x6483845364538643856286526452635243213240214021306320
private theorem box20212_12_gram10_checked : box20212_12_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_12_gram10_run (by decide +kernel)

def box20212_12_gram0 : Tree 12 := .split 60 0x84534253854382434051432150213240214021308453425365926052405143215021324021402130425392434051432150213240214021304051432150213240214021304253405143215021324021402130425340514321502132402130425343213240213032104321823021303210ba71214021303210 5 6 (84807087289925) box20212_12_gram1 box20212_12_gram10
private theorem box20212_12_gram0_checked : box20212_12_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_12_start = true :=
  Tree.checkToFrom_split_eq box20212_12_gram0_run box20212_12_gram0_left_eq box20212_12_gram0_right_eq box20212_12_gram1_checked box20212_12_gram10_checked

def box20212_12 : CoherenceTree 12 := .box box20212_12_gram0

theorem box20212_12_checked : box20212_12.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box20212_12_gram0)
    box20212_12_start_eq box20212_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
