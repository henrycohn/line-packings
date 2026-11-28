module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18788_5_start : Option (Grid 12) := box18788_5_startRows.map Grid.ofRows
private theorem box18788_5_start_eq : (some (angleStart row18788Pattern row18788Cuts (205635062673177, 206004498580110))) = box18788_5_start := by decide +kernel

private def box18788_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_start.bind (run row18788Orientation.signs 12 0x615265322130321021532130321021532130321061532153))).map Grid.toRows)
private def box18788_5_gram0_run0 : Option (Grid 12) := box18788_5_gram0_run0Rows.map Grid.ofRows
private theorem box18788_5_gram0_run0_eq : (box18788_5_start.bind (run row18788Orientation.signs 12 0x615265322130321021532130321021532130321061532153)) = box18788_5_gram0_run0 := by decide +kernel

private theorem box18788_5_gram0_run : box18788_5_start.bind (run row18788Orientation.signs 12 0x615265322130321021532130321021532130321061532153) = box18788_5_gram0_run0 :=
  box18788_5_gram0_run0_eq

private def box18788_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram0_run0 0 0 4 5 (114756288986714) false).map Grid.toRows)
private def box18788_5_gram0_left : Option (Grid 12) := box18788_5_gram0_leftRows.map Grid.ofRows
private theorem box18788_5_gram0_left_eq : splitChild? row18788Orientation.signs box18788_5_gram0_run0 0 0 4 5 (114756288986714) false = box18788_5_gram0_left := by decide +kernel

private def box18788_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram0_run0 0 0 4 5 (114756288986714) true).map Grid.toRows)
private def box18788_5_gram0_right : Option (Grid 12) := box18788_5_gram0_rightRows.map Grid.ofRows
private theorem box18788_5_gram0_right_eq : splitChild? row18788Orientation.signs box18788_5_gram0_run0 0 0 4 5 (114756288986714) true = box18788_5_gram0_right := by decide +kernel

private def box18788_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram0_left.bind (run row18788Orientation.signs 18 0x213032104365215365322130321064532153213032108194915421534351213042103210))).map Grid.toRows)
private def box18788_5_gram1_run0 : Option (Grid 12) := box18788_5_gram1_run0Rows.map Grid.ofRows
private theorem box18788_5_gram1_run0_eq : (box18788_5_gram0_left.bind (run row18788Orientation.signs 18 0x213032104365215365322130321064532153213032108194915421534351213042103210)) = box18788_5_gram1_run0 := by decide +kernel

private theorem box18788_5_gram1_run : box18788_5_gram0_left.bind (run row18788Orientation.signs 18 0x213032104365215365322130321064532153213032108194915421534351213042103210) = box18788_5_gram1_run0 :=
  box18788_5_gram1_run0_eq

private def box18788_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram1_run0 0 0 3 4 (144388998578718) false).map Grid.toRows)
private def box18788_5_gram1_left : Option (Grid 12) := box18788_5_gram1_leftRows.map Grid.ofRows
private theorem box18788_5_gram1_left_eq : splitChild? row18788Orientation.signs box18788_5_gram1_run0 0 0 3 4 (144388998578718) false = box18788_5_gram1_left := by decide +kernel

private def box18788_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram1_run0 0 0 3 4 (144388998578718) true).map Grid.toRows)
private def box18788_5_gram1_right : Option (Grid 12) := box18788_5_gram1_rightRows.map Grid.ofRows
private theorem box18788_5_gram1_right_eq : splitChild? row18788Orientation.signs box18788_5_gram1_run0 0 0 3 4 (144388998578718) true = box18788_5_gram1_right := by decide +kernel

private def box18788_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram1_left.bind (run row18788Orientation.signs 32 0x4362326164314231632161302130321042864365826561846084536463548593829354632163645365438143653261326032934140312130321043658194618463549154546364532153814365325341))).map Grid.toRows)
private def box18788_5_gram2_run0 : Option (Grid 12) := box18788_5_gram2_run0Rows.map Grid.ofRows
private theorem box18788_5_gram2_run0_eq : (box18788_5_gram1_left.bind (run row18788Orientation.signs 32 0x4362326164314231632161302130321042864365826561846084536463548593829354632163645365438143653261326032934140312130321043658194618463549154546364532153814365325341)) = box18788_5_gram2_run0 := by decide +kernel

private def box18788_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram2_run0.bind (run row18788Orientation.signs 8 0x43623261643142316321613021303210))).map Grid.toRows)
private def box18788_5_gram2_run32 : Option (Grid 12) := box18788_5_gram2_run32Rows.map Grid.ofRows
private theorem box18788_5_gram2_run32_eq : (box18788_5_gram2_run0.bind (run row18788Orientation.signs 8 0x43623261643142316321613021303210)) = box18788_5_gram2_run32 := by decide +kernel

private theorem box18788_5_gram2_run : box18788_5_gram1_left.bind (run row18788Orientation.signs 40 0x4362326164314231632161302130321042864365826561846084536463548593829354632163645365438143653261326032934140312130321043658194618463549154546364532153814365325341) = box18788_5_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 8 0x4362326164314231632161302130321042864365826561846084536463548593829354632163645365438143653261326032934140312130321043658194618463549154546364532153814365325341 box18788_5_gram2_run0_eq (box18788_5_gram2_run32_eq)

def box18788_5_gram2 : Tree 12 := .close 40 0x4362326164314231632161302130321042864365826561846084536463548593829354632163645365438143653261326032934140312130321043658194618463549154546364532153814365325341
private theorem box18788_5_gram2_checked : box18788_5_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_5_gram2_run (by decide +kernel)

private def box18788_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram1_right.bind (run row18788Orientation.signs 1 0x4031))).map Grid.toRows)
private def box18788_5_gram3_run0 : Option (Grid 12) := box18788_5_gram3_run0Rows.map Grid.ofRows
private theorem box18788_5_gram3_run0_eq : (box18788_5_gram1_right.bind (run row18788Orientation.signs 1 0x4031)) = box18788_5_gram3_run0 := by decide +kernel

private theorem box18788_5_gram3_run : box18788_5_gram1_right.bind (run row18788Orientation.signs 1 0x4031) = box18788_5_gram3_run0 :=
  box18788_5_gram3_run0_eq

private def box18788_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram3_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box18788_5_gram3_left : Option (Grid 12) := box18788_5_gram3_leftRows.map Grid.ofRows
private theorem box18788_5_gram3_left_eq : splitChild? row18788Orientation.signs box18788_5_gram3_run0 0 0 4 5 (69132184190016) false = box18788_5_gram3_left := by decide +kernel

private def box18788_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram3_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box18788_5_gram3_right : Option (Grid 12) := box18788_5_gram3_rightRows.map Grid.ofRows
private theorem box18788_5_gram3_right_eq : splitChild? row18788Orientation.signs box18788_5_gram3_run0 0 0 4 5 (69132184190016) true = box18788_5_gram3_right := by decide +kernel

private def box18788_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram3_left.bind (run row18788Orientation.signs 13 0x1052504242314286829392539341984091549054645390515041))).map Grid.toRows)
private def box18788_5_gram4_run0 : Option (Grid 12) := box18788_5_gram4_run0Rows.map Grid.ofRows
private theorem box18788_5_gram4_run0_eq : (box18788_5_gram3_left.bind (run row18788Orientation.signs 13 0x1052504242314286829392539341984091549054645390515041)) = box18788_5_gram4_run0 := by decide +kernel

private theorem box18788_5_gram4_run : box18788_5_gram3_left.bind (run row18788Orientation.signs 13 0x1052504242314286829392539341984091549054645390515041) = box18788_5_gram4_run0 :=
  box18788_5_gram4_run0_eq

def box18788_5_gram4 : Tree 12 := .close 13 0x1052504242314286829392539341984091549054645390515041
private theorem box18788_5_gram4_checked : box18788_5_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_5_gram4_run (by decide +kernel)

private def box18788_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram3_right.bind (run row18788Orientation.signs 32 0x603232414310406260426431423132104286618460848293406264314231932182402130321042866184608482938163925321534062934282402130321042866084829392532153934261326032643142319321824021303210428661848293816321536132643142318240213032104286618481632153613264314231932182402130321042866184829381632153613264314231932198402130321061848163215361329051934150212130321081949154215353415041))).map Grid.toRows)
private def box18788_5_gram5_run0 : Option (Grid 12) := box18788_5_gram5_run0Rows.map Grid.ofRows
private theorem box18788_5_gram5_run0_eq : (box18788_5_gram3_right.bind (run row18788Orientation.signs 32 0x603232414310406260426431423132104286618460848293406264314231932182402130321042866184608482938163925321534062934282402130321042866084829392532153934261326032643142319321824021303210428661848293816321536132643142318240213032104286618481632153613264314231932182402130321042866184829381632153613264314231932198402130321061848163215361329051934150212130321081949154215353415041)) = box18788_5_gram5_run0 := by decide +kernel

private def box18788_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram5_run0.bind (run row18788Orientation.signs 32 0x6032324143104062604264314231321042866184608482934062643142319321824021303210428661846084829381639253215340629342824021303210428660848293925321539342613260326431423193218240213032104286618482938163215361326431423182402130321042866184816321536132))).map Grid.toRows)
private def box18788_5_gram5_run32 : Option (Grid 12) := box18788_5_gram5_run32Rows.map Grid.ofRows
private theorem box18788_5_gram5_run32_eq : (box18788_5_gram5_run0.bind (run row18788Orientation.signs 32 0x6032324143104062604264314231321042866184608482934062643142319321824021303210428661846084829381639253215340629342824021303210428660848293925321539342613260326431423193218240213032104286618482938163215361326431423182402130321042866184816321536132)) = box18788_5_gram5_run32 := by decide +kernel

private def box18788_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram5_run32.bind (run row18788Orientation.signs 29 0x60323241431040626042643142313210428661846084829340626431423193218240213032104286618460848293816392532153406293428240))).map Grid.toRows)
private def box18788_5_gram5_run64 : Option (Grid 12) := box18788_5_gram5_run64Rows.map Grid.ofRows
private theorem box18788_5_gram5_run64_eq : (box18788_5_gram5_run32.bind (run row18788Orientation.signs 29 0x60323241431040626042643142313210428661846084829340626431423193218240213032104286618460848293816392532153406293428240)) = box18788_5_gram5_run64 := by decide +kernel

private theorem box18788_5_gram5_run : box18788_5_gram3_right.bind (run row18788Orientation.signs 93 0x603232414310406260426431423132104286618460848293406264314231932182402130321042866184608482938163925321534062934282402130321042866084829392532153934261326032643142319321824021303210428661848293816321536132643142318240213032104286618481632153613264314231932182402130321042866184829381632153613264314231932198402130321061848163215361329051934150212130321081949154215353415041) = box18788_5_gram5_run64 :=
  run_from_eq row18788Orientation.signs 32 61 0x603232414310406260426431423132104286618460848293406264314231932182402130321042866184608482938163925321534062934282402130321042866084829392532153934261326032643142319321824021303210428661848293816321536132643142318240213032104286618481632153613264314231932182402130321042866184829381632153613264314231932198402130321061848163215361329051934150212130321081949154215353415041 box18788_5_gram5_run0_eq (run_from_eq row18788Orientation.signs 32 29 0x6032324143104062604264314231321042866184608482934062643142319321824021303210428661846084829381639253215340629342824021303210428660848293925321539342613260326431423193218240213032104286618482938163215361326431423182402130321042866184816321536132 box18788_5_gram5_run32_eq (box18788_5_gram5_run64_eq))

def box18788_5_gram5 : Tree 12 := .close 93 0x603232414310406260426431423132104286618460848293406264314231932182402130321042866184608482938163925321534062934282402130321042866084829392532153934261326032643142319321824021303210428661848293816321536132643142318240213032104286618481632153613264314231932182402130321042866184829381632153613264314231932198402130321061848163215361329051934150212130321081949154215353415041
private theorem box18788_5_gram5_checked : box18788_5_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box18788_5_gram5_run (by decide +kernel)

def box18788_5_gram3 : Tree 12 := .split 1 0x4031 4 5 (69132184190016) box18788_5_gram4 box18788_5_gram5
private theorem box18788_5_gram3_checked : box18788_5_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_5_gram3_run box18788_5_gram3_left_eq box18788_5_gram3_right_eq box18788_5_gram4_checked box18788_5_gram5_checked

def box18788_5_gram1 : Tree 12 := .split 18 0x213032104365215365322130321064532153213032108194915421534351213042103210 3 4 (144388998578718) box18788_5_gram2 box18788_5_gram3
private theorem box18788_5_gram1_checked : box18788_5_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_5_gram1_run box18788_5_gram1_left_eq box18788_5_gram1_right_eq box18788_5_gram2_checked box18788_5_gram3_checked

private def box18788_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram0_right.bind (run row18788Orientation.signs 25 0x321021539152a05242a1a671502121303210a254425321536132603242312130321021532130321043852153213042103210))).map Grid.toRows)
private def box18788_5_gram6_run0 : Option (Grid 12) := box18788_5_gram6_run0Rows.map Grid.ofRows
private theorem box18788_5_gram6_run0_eq : (box18788_5_gram0_right.bind (run row18788Orientation.signs 25 0x321021539152a05242a1a671502121303210a254425321536132603242312130321021532130321043852153213042103210)) = box18788_5_gram6_run0 := by decide +kernel

private theorem box18788_5_gram6_run : box18788_5_gram0_right.bind (run row18788Orientation.signs 25 0x321021539152a05242a1a671502121303210a254425321536132603242312130321021532130321043852153213042103210) = box18788_5_gram6_run0 :=
  box18788_5_gram6_run0_eq

private def box18788_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram6_run0 0 0 3 4 (137704810948886) false).map Grid.toRows)
private def box18788_5_gram6_left : Option (Grid 12) := box18788_5_gram6_leftRows.map Grid.ofRows
private theorem box18788_5_gram6_left_eq : splitChild? row18788Orientation.signs box18788_5_gram6_run0 0 0 3 4 (137704810948886) false = box18788_5_gram6_left := by decide +kernel

private def box18788_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram6_run0 0 0 3 4 (137704810948886) true).map Grid.toRows)
private def box18788_5_gram6_right : Option (Grid 12) := box18788_5_gram6_rightRows.map Grid.ofRows
private theorem box18788_5_gram6_right_eq : splitChild? row18788Orientation.signs box18788_5_gram6_run0 0 0 3 4 (137704810948886) true = box18788_5_gram6_right := by decide +kernel

private def box18788_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341))).map Grid.toRows)
private def box18788_5_gram7_run0 : Option (Grid 12) := box18788_5_gram7_run0Rows.map Grid.ofRows
private theorem box18788_5_gram7_run0_eq : (box18788_5_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341)) = box18788_5_gram7_run0 := by decide +kernel

private theorem box18788_5_gram7_run : box18788_5_gram6_left.bind (run row18788Orientation.signs 3 0x985381439341) = box18788_5_gram7_run0 :=
  box18788_5_gram7_run0_eq

private def box18788_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram7_run0 0 0 4 5 (154951707442658) false).map Grid.toRows)
private def box18788_5_gram7_left : Option (Grid 12) := box18788_5_gram7_leftRows.map Grid.ofRows
private theorem box18788_5_gram7_left_eq : splitChild? row18788Orientation.signs box18788_5_gram7_run0 0 0 4 5 (154951707442658) false = box18788_5_gram7_left := by decide +kernel

private def box18788_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram7_run0 0 0 4 5 (154951707442658) true).map Grid.toRows)
private def box18788_5_gram7_right : Option (Grid 12) := box18788_5_gram7_rightRows.map Grid.ofRows
private theorem box18788_5_gram7_right_eq : splitChild? row18788Orientation.signs box18788_5_gram7_run0 0 0 4 5 (154951707442658) true = box18788_5_gram7_right := by decide +kernel

private def box18788_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram7_left.bind (run row18788Orientation.signs 9 0x618498409085905185409154645342534051))).map Grid.toRows)
private def box18788_5_gram8_run0 : Option (Grid 12) := box18788_5_gram8_run0Rows.map Grid.ofRows
private theorem box18788_5_gram8_run0_eq : (box18788_5_gram7_left.bind (run row18788Orientation.signs 9 0x618498409085905185409154645342534051)) = box18788_5_gram8_run0 := by decide +kernel

private theorem box18788_5_gram8_run : box18788_5_gram7_left.bind (run row18788Orientation.signs 9 0x618498409085905185409154645342534051) = box18788_5_gram8_run0 :=
  box18788_5_gram8_run0_eq

private def box18788_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram8_run0 0 0 3 4 (103554967133274) false).map Grid.toRows)
private def box18788_5_gram8_left : Option (Grid 12) := box18788_5_gram8_leftRows.map Grid.ofRows
private theorem box18788_5_gram8_left_eq : splitChild? row18788Orientation.signs box18788_5_gram8_run0 0 0 3 4 (103554967133274) false = box18788_5_gram8_left := by decide +kernel

private def box18788_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_5_gram8_run0 0 0 3 4 (103554967133274) true).map Grid.toRows)
private def box18788_5_gram8_right : Option (Grid 12) := box18788_5_gram8_rightRows.map Grid.ofRows
private theorem box18788_5_gram8_right_eq : splitChild? row18788Orientation.signs box18788_5_gram8_run0 0 0 3 4 (103554967133274) true = box18788_5_gram8_right := by decide +kernel

private def box18788_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram8_left.bind (run row18788Orientation.signs 32 0xa261a621a640a24021303210a195a985918521a46184426364538143a043a342a0426532613242a1854153414031a921a240324021306320321081954385918521a491846084426364538543a2438143a0436532a34153414031a340))).map Grid.toRows)
private def box18788_5_gram9_run0 : Option (Grid 12) := box18788_5_gram9_run0Rows.map Grid.ofRows
private theorem box18788_5_gram9_run0_eq : (box18788_5_gram8_left.bind (run row18788Orientation.signs 32 0xa261a621a640a24021303210a195a985918521a46184426364538143a043a342a0426532613242a1854153414031a921a240324021306320321081954385918521a491846084426364538543a2438143a0436532a34153414031a340)) = box18788_5_gram9_run0 := by decide +kernel

private def box18788_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram9_run0.bind (run row18788Orientation.signs 14 0xa261a621a640a24021303210a195a985918521a46184426364538143))).map Grid.toRows)
private def box18788_5_gram9_run32 : Option (Grid 12) := box18788_5_gram9_run32Rows.map Grid.ofRows
private theorem box18788_5_gram9_run32_eq : (box18788_5_gram9_run0.bind (run row18788Orientation.signs 14 0xa261a621a640a24021303210a195a985918521a46184426364538143)) = box18788_5_gram9_run32 := by decide +kernel

private theorem box18788_5_gram9_run : box18788_5_gram8_left.bind (run row18788Orientation.signs 46 0xa261a621a640a24021303210a195a985918521a46184426364538143a043a342a0426532613242a1854153414031a921a240324021306320321081954385918521a491846084426364538543a2438143a0436532a34153414031a340) = box18788_5_gram9_run32 :=
  run_from_eq row18788Orientation.signs 32 14 0xa261a621a640a24021303210a195a985918521a46184426364538143a043a342a0426532613242a1854153414031a921a240324021306320321081954385918521a491846084426364538543a2438143a0436532a34153414031a340 box18788_5_gram9_run0_eq (box18788_5_gram9_run32_eq)

def box18788_5_gram9 : Tree 12 := .close 46 0xa261a621a640a24021303210a195a985918521a46184426364538143a043a342a0426532613242a1854153414031a921a240324021306320321081954385918521a491846084426364538543a2438143a0436532a34153414031a340
private theorem box18788_5_gram9_checked : box18788_5_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box18788_5_gram9_run (by decide +kernel)

private def box18788_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031))).map Grid.toRows)
private def box18788_5_gram10_run0 : Option (Grid 12) := box18788_5_gram10_run0Rows.map Grid.ofRows
private theorem box18788_5_gram10_run0_eq : (box18788_5_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031)) = box18788_5_gram10_run0 := by decide +kernel

private theorem box18788_5_gram10_run : box18788_5_gram8_right.bind (run row18788Orientation.signs 15 0x643242316321432142602130321061846084426321538143534164314031) = box18788_5_gram10_run0 :=
  box18788_5_gram10_run0_eq

def box18788_5_gram10 : Tree 12 := .close 15 0x643242316321432142602130321061846084426321538143534164314031
private theorem box18788_5_gram10_checked : box18788_5_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_5_gram10_run (by decide +kernel)

def box18788_5_gram8 : Tree 12 := .split 9 0x618498409085905185409154645342534051 3 4 (103554967133274) box18788_5_gram9 box18788_5_gram10
private theorem box18788_5_gram8_checked : box18788_5_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box18788_5_gram8_run box18788_5_gram8_left_eq box18788_5_gram8_right_eq box18788_5_gram9_checked box18788_5_gram10_checked

private def box18788_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram7_right.bind (run row18788Orientation.signs 6 0x543232515341423143855483))).map Grid.toRows)
private def box18788_5_gram11_run0 : Option (Grid 12) := box18788_5_gram11_run0Rows.map Grid.ofRows
private theorem box18788_5_gram11_run0_eq : (box18788_5_gram7_right.bind (run row18788Orientation.signs 6 0x543232515341423143855483)) = box18788_5_gram11_run0 := by decide +kernel

private theorem box18788_5_gram11_run : box18788_5_gram7_right.bind (run row18788Orientation.signs 6 0x543232515341423143855483) = box18788_5_gram11_run0 :=
  box18788_5_gram11_run0_eq

def box18788_5_gram11 : Tree 12 := .close 6 0x543232515341423143855483
private theorem box18788_5_gram11_checked : box18788_5_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box18788_5_gram11_run (by decide +kernel)

def box18788_5_gram7 : Tree 12 := .split 3 0x985381439341 4 5 (154951707442658) box18788_5_gram8 box18788_5_gram11
private theorem box18788_5_gram7_checked : box18788_5_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box18788_5_gram7_run box18788_5_gram7_left_eq box18788_5_gram7_right_eq box18788_5_gram8_checked box18788_5_gram11_checked

private def box18788_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_5_gram6_right.bind (run row18788Orientation.signs 21 0x432142606420431042866084825464324051423150312130321042532153543253415432643142314031))).map Grid.toRows)
private def box18788_5_gram12_run0 : Option (Grid 12) := box18788_5_gram12_run0Rows.map Grid.ofRows
private theorem box18788_5_gram12_run0_eq : (box18788_5_gram6_right.bind (run row18788Orientation.signs 21 0x432142606420431042866084825464324051423150312130321042532153543253415432643142314031)) = box18788_5_gram12_run0 := by decide +kernel

private theorem box18788_5_gram12_run : box18788_5_gram6_right.bind (run row18788Orientation.signs 21 0x432142606420431042866084825464324051423150312130321042532153543253415432643142314031) = box18788_5_gram12_run0 :=
  box18788_5_gram12_run0_eq

def box18788_5_gram12 : Tree 12 := .close 21 0x432142606420431042866084825464324051423150312130321042532153543253415432643142314031
private theorem box18788_5_gram12_checked : box18788_5_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box18788_5_gram12_run (by decide +kernel)

def box18788_5_gram6 : Tree 12 := .split 25 0x321021539152a05242a1a671502121303210a254425321536132603242312130321021532130321043852153213042103210 3 4 (137704810948886) box18788_5_gram7 box18788_5_gram12
private theorem box18788_5_gram6_checked : box18788_5_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_5_gram6_run box18788_5_gram6_left_eq box18788_5_gram6_right_eq box18788_5_gram7_checked box18788_5_gram12_checked

def box18788_5_gram0 : Tree 12 := .split 12 0x615265322130321021532130321021532130321061532153 4 5 (114756288986714) box18788_5_gram1 box18788_5_gram6
private theorem box18788_5_gram0_checked : box18788_5_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_5_start = true :=
  Tree.checkToFrom_split_eq box18788_5_gram0_run box18788_5_gram0_left_eq box18788_5_gram0_right_eq box18788_5_gram1_checked box18788_5_gram6_checked

def box18788_5 : CoherenceTree 12 := .box box18788_5_gram0

theorem box18788_5_checked : box18788_5.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18788_5_gram0)
    box18788_5_start_eq box18788_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
