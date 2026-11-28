module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18788_6_start : Option (Grid 12) := box18788_6_startRows.map Grid.ofRows
private theorem box18788_6_start_eq : (some (angleStart row18788Pattern row18788Cuts (206004498580110, 206373934487043))) = box18788_6_start := by decide +kernel

private def box18788_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_start.bind (run row18788Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210))).map Grid.toRows)
private def box18788_6_gram0_run0 : Option (Grid 12) := box18788_6_gram0_run0Rows.map Grid.ofRows
private theorem box18788_6_gram0_run0_eq : (box18788_6_start.bind (run row18788Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210)) = box18788_6_gram0_run0 := by decide +kernel

private theorem box18788_6_gram0_run : box18788_6_start.bind (run row18788Orientation.signs 13 0x6152653232102153213032102153213032106153215321303210) = box18788_6_gram0_run0 :=
  box18788_6_gram0_run0_eq

private def box18788_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram0_run0 0 0 4 5 (115447380884958) false).map Grid.toRows)
private def box18788_6_gram0_left : Option (Grid 12) := box18788_6_gram0_leftRows.map Grid.ofRows
private theorem box18788_6_gram0_left_eq : splitChild? row18788Orientation.signs box18788_6_gram0_run0 0 0 4 5 (115447380884958) false = box18788_6_gram0_left := by decide +kernel

private def box18788_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram0_run0 0 0 4 5 (115447380884958) true).map Grid.toRows)
private def box18788_6_gram0_right : Option (Grid 12) := box18788_6_gram0_rightRows.map Grid.ofRows
private theorem box18788_6_gram0_right_eq : splitChild? row18788Orientation.signs box18788_6_gram0_run0 0 0 4 5 (115447380884958) true = box18788_6_gram0_right := by decide +kernel

private def box18788_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram0_left.bind (run row18788Orientation.signs 11 0x32102130321021532130321081949154215343512130))).map Grid.toRows)
private def box18788_6_gram1_run0 : Option (Grid 12) := box18788_6_gram1_run0Rows.map Grid.ofRows
private theorem box18788_6_gram1_run0_eq : (box18788_6_gram0_left.bind (run row18788Orientation.signs 11 0x32102130321021532130321081949154215343512130)) = box18788_6_gram1_run0 := by decide +kernel

private theorem box18788_6_gram1_run : box18788_6_gram0_left.bind (run row18788Orientation.signs 11 0x32102130321021532130321081949154215343512130) = box18788_6_gram1_run0 :=
  box18788_6_gram1_run0_eq

private def box18788_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram1_run0 0 0 3 4 (141044229993370) false).map Grid.toRows)
private def box18788_6_gram1_left : Option (Grid 12) := box18788_6_gram1_leftRows.map Grid.ofRows
private theorem box18788_6_gram1_left_eq : splitChild? row18788Orientation.signs box18788_6_gram1_run0 0 0 3 4 (141044229993370) false = box18788_6_gram1_left := by decide +kernel

private def box18788_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram1_run0 0 0 3 4 (141044229993370) true).map Grid.toRows)
private def box18788_6_gram1_right : Option (Grid 12) := box18788_6_gram1_rightRows.map Grid.ofRows
private theorem box18788_6_gram1_right_eq : splitChild? row18788Orientation.signs box18788_6_gram1_run0 0 0 3 4 (141044229993370) true = box18788_6_gram1_right := by decide +kernel

private def box18788_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram1_left.bind (run row18788Orientation.signs 26 0x61526532326163212130321061845364216364536543814365326132321043658194618463549154546364532153814365325341))).map Grid.toRows)
private def box18788_6_gram2_run0 : Option (Grid 12) := box18788_6_gram2_run0Rows.map Grid.ofRows
private theorem box18788_6_gram2_run0_eq : (box18788_6_gram1_left.bind (run row18788Orientation.signs 26 0x61526532326163212130321061845364216364536543814365326132321043658194618463549154546364532153814365325341)) = box18788_6_gram2_run0 := by decide +kernel

private theorem box18788_6_gram2_run : box18788_6_gram1_left.bind (run row18788Orientation.signs 26 0x61526532326163212130321061845364216364536543814365326132321043658194618463549154546364532153814365325341) = box18788_6_gram2_run0 :=
  box18788_6_gram2_run0_eq

def box18788_6_gram2 : Tree 12 := .close 26 0x61526532326163212130321061845364216364536543814365326132321043658194618463549154546364532153814365325341
private theorem box18788_6_gram2_checked : box18788_6_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_6_gram2_run (by decide +kernel)

private def box18788_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram1_right.bind (run row18788Orientation.signs 1 0x4031))).map Grid.toRows)
private def box18788_6_gram3_run0 : Option (Grid 12) := box18788_6_gram3_run0Rows.map Grid.ofRows
private theorem box18788_6_gram3_run0_eq : (box18788_6_gram1_right.bind (run row18788Orientation.signs 1 0x4031)) = box18788_6_gram3_run0 := by decide +kernel

private theorem box18788_6_gram3_run : box18788_6_gram1_right.bind (run row18788Orientation.signs 1 0x4031) = box18788_6_gram3_run0 :=
  box18788_6_gram3_run0_eq

private def box18788_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram3_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box18788_6_gram3_left : Option (Grid 12) := box18788_6_gram3_leftRows.map Grid.ofRows
private theorem box18788_6_gram3_left_eq : splitChild? row18788Orientation.signs box18788_6_gram3_run0 0 0 4 5 (69984104083915) false = box18788_6_gram3_left := by decide +kernel

private def box18788_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram3_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box18788_6_gram3_right : Option (Grid 12) := box18788_6_gram3_rightRows.map Grid.ofRows
private theorem box18788_6_gram3_right_eq : splitChild? row18788Orientation.signs box18788_6_gram3_run0 0 0 4 5 (69984104083915) true = box18788_6_gram3_right := by decide +kernel

private def box18788_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram3_left.bind (run row18788Orientation.signs 17 0x50212150213032102194504242314286829392539341984091549054645390515041))).map Grid.toRows)
private def box18788_6_gram4_run0 : Option (Grid 12) := box18788_6_gram4_run0Rows.map Grid.ofRows
private theorem box18788_6_gram4_run0_eq : (box18788_6_gram3_left.bind (run row18788Orientation.signs 17 0x50212150213032102194504242314286829392539341984091549054645390515041)) = box18788_6_gram4_run0 := by decide +kernel

private theorem box18788_6_gram4_run : box18788_6_gram3_left.bind (run row18788Orientation.signs 17 0x50212150213032102194504242314286829392539341984091549054645390515041) = box18788_6_gram4_run0 :=
  box18788_6_gram4_run0_eq

def box18788_6_gram4 : Tree 12 := .close 17 0x50212150213032102194504242314286829392539341984091549054645390515041
private theorem box18788_6_gram4_checked : box18788_6_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_6_gram4_run (by decide +kernel)

private def box18788_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram3_right.bind (run row18788Orientation.signs 26 0x42866184829381632153613264319321984061848163905164315021213032102130321021536132934121303210915421535341))).map Grid.toRows)
private def box18788_6_gram5_run0 : Option (Grid 12) := box18788_6_gram5_run0Rows.map Grid.ofRows
private theorem box18788_6_gram5_run0_eq : (box18788_6_gram3_right.bind (run row18788Orientation.signs 26 0x42866184829381632153613264319321984061848163905164315021213032102130321021536132934121303210915421535341)) = box18788_6_gram5_run0 := by decide +kernel

private theorem box18788_6_gram5_run : box18788_6_gram3_right.bind (run row18788Orientation.signs 26 0x42866184829381632153613264319321984061848163905164315021213032102130321021536132934121303210915421535341) = box18788_6_gram5_run0 :=
  box18788_6_gram5_run0_eq

private def box18788_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram5_run0 0 0 3 4 (173709082240206) false).map Grid.toRows)
private def box18788_6_gram5_left : Option (Grid 12) := box18788_6_gram5_leftRows.map Grid.ofRows
private theorem box18788_6_gram5_left_eq : splitChild? row18788Orientation.signs box18788_6_gram5_run0 0 0 3 4 (173709082240206) false = box18788_6_gram5_left := by decide +kernel

private def box18788_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram5_run0 0 0 3 4 (173709082240206) true).map Grid.toRows)
private def box18788_6_gram5_right : Option (Grid 12) := box18788_6_gram5_rightRows.map Grid.ofRows
private theorem box18788_6_gram5_right_eq : splitChild? row18788Orientation.signs box18788_6_gram5_run0 0 0 3 4 (173709082240206) true = box18788_6_gram5_right := by decide +kernel

private def box18788_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram5_left.bind (run row18788Orientation.signs 19 0x6042603232614231603121303210428661848293925321538143934293415341643142314031))).map Grid.toRows)
private def box18788_6_gram6_run0 : Option (Grid 12) := box18788_6_gram6_run0Rows.map Grid.ofRows
private theorem box18788_6_gram6_run0_eq : (box18788_6_gram5_left.bind (run row18788Orientation.signs 19 0x6042603232614231603121303210428661848293925321538143934293415341643142314031)) = box18788_6_gram6_run0 := by decide +kernel

private theorem box18788_6_gram6_run : box18788_6_gram5_left.bind (run row18788Orientation.signs 19 0x6042603232614231603121303210428661848293925321538143934293415341643142314031) = box18788_6_gram6_run0 :=
  box18788_6_gram6_run0_eq

def box18788_6_gram6 : Tree 12 := .close 19 0x6042603232614231603121303210428661848293925321538143934293415341643142314031
private theorem box18788_6_gram6_checked : box18788_6_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_6_gram6_run (by decide +kernel)

private def box18788_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram5_right.bind (run row18788Orientation.signs 19 0x2051504140314321215021303210428682939253215393425341504164314231403121303210))).map Grid.toRows)
private def box18788_6_gram7_run0 : Option (Grid 12) := box18788_6_gram7_run0Rows.map Grid.ofRows
private theorem box18788_6_gram7_run0_eq : (box18788_6_gram5_right.bind (run row18788Orientation.signs 19 0x2051504140314321215021303210428682939253215393425341504164314231403121303210)) = box18788_6_gram7_run0 := by decide +kernel

private theorem box18788_6_gram7_run : box18788_6_gram5_right.bind (run row18788Orientation.signs 19 0x2051504140314321215021303210428682939253215393425341504164314231403121303210) = box18788_6_gram7_run0 :=
  box18788_6_gram7_run0_eq

def box18788_6_gram7 : Tree 12 := .close 19 0x2051504140314321215021303210428682939253215393425341504164314231403121303210
private theorem box18788_6_gram7_checked : box18788_6_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_6_gram7_run (by decide +kernel)

def box18788_6_gram5 : Tree 12 := .split 26 0x42866184829381632153613264319321984061848163905164315021213032102130321021536132934121303210915421535341 3 4 (173709082240206) box18788_6_gram6 box18788_6_gram7
private theorem box18788_6_gram5_checked : box18788_6_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_6_gram5_run box18788_6_gram5_left_eq box18788_6_gram5_right_eq box18788_6_gram6_checked box18788_6_gram7_checked

def box18788_6_gram3 : Tree 12 := .split 1 0x4031 4 5 (69984104083915) box18788_6_gram4 box18788_6_gram5
private theorem box18788_6_gram3_checked : box18788_6_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_6_gram3_run box18788_6_gram3_left_eq box18788_6_gram3_right_eq box18788_6_gram4_checked box18788_6_gram5_checked

def box18788_6_gram1 : Tree 12 := .split 11 0x32102130321021532130321081949154215343512130 3 4 (141044229993370) box18788_6_gram2 box18788_6_gram3
private theorem box18788_6_gram1_checked : box18788_6_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_6_gram1_run box18788_6_gram1_left_eq box18788_6_gram1_right_eq box18788_6_gram2_checked box18788_6_gram3_checked

private def box18788_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram0_right.bind (run row18788Orientation.signs 19 0xa052a25461322130321021534231502121303210425321532130321043852153915221304210))).map Grid.toRows)
private def box18788_6_gram8_run0 : Option (Grid 12) := box18788_6_gram8_run0Rows.map Grid.ofRows
private theorem box18788_6_gram8_run0_eq : (box18788_6_gram0_right.bind (run row18788Orientation.signs 19 0xa052a25461322130321021534231502121303210425321532130321043852153915221304210)) = box18788_6_gram8_run0 := by decide +kernel

private theorem box18788_6_gram8_run : box18788_6_gram0_right.bind (run row18788Orientation.signs 19 0xa052a25461322130321021534231502121303210425321532130321043852153915221304210) = box18788_6_gram8_run0 :=
  box18788_6_gram8_run0_eq

private def box18788_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram8_run0 0 0 3 4 (139535454191940) false).map Grid.toRows)
private def box18788_6_gram8_left : Option (Grid 12) := box18788_6_gram8_leftRows.map Grid.ofRows
private theorem box18788_6_gram8_left_eq : splitChild? row18788Orientation.signs box18788_6_gram8_run0 0 0 3 4 (139535454191940) false = box18788_6_gram8_left := by decide +kernel

private def box18788_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram8_run0 0 0 3 4 (139535454191940) true).map Grid.toRows)
private def box18788_6_gram8_right : Option (Grid 12) := box18788_6_gram8_rightRows.map Grid.ofRows
private theorem box18788_6_gram8_right_eq : splitChild? row18788Orientation.signs box18788_6_gram8_run0 0 0 3 4 (139535454191940) true = box18788_6_gram8_right := by decide +kernel

private def box18788_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram8_left.bind (run row18788Orientation.signs 6 0x548398538143a043a3419341))).map Grid.toRows)
private def box18788_6_gram9_run0 : Option (Grid 12) := box18788_6_gram9_run0Rows.map Grid.ofRows
private theorem box18788_6_gram9_run0_eq : (box18788_6_gram8_left.bind (run row18788Orientation.signs 6 0x548398538143a043a3419341)) = box18788_6_gram9_run0 := by decide +kernel

private theorem box18788_6_gram9_run : box18788_6_gram8_left.bind (run row18788Orientation.signs 6 0x548398538143a043a3419341) = box18788_6_gram9_run0 :=
  box18788_6_gram9_run0_eq

private def box18788_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram9_run0 0 0 4 5 (154781282219587) false).map Grid.toRows)
private def box18788_6_gram9_left : Option (Grid 12) := box18788_6_gram9_leftRows.map Grid.ofRows
private theorem box18788_6_gram9_left_eq : splitChild? row18788Orientation.signs box18788_6_gram9_run0 0 0 4 5 (154781282219587) false = box18788_6_gram9_left := by decide +kernel

private def box18788_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram9_run0 0 0 4 5 (154781282219587) true).map Grid.toRows)
private def box18788_6_gram9_right : Option (Grid 12) := box18788_6_gram9_rightRows.map Grid.ofRows
private theorem box18788_6_gram9_right_eq : splitChild? row18788Orientation.signs box18788_6_gram9_run0 0 0 4 5 (154781282219587) true = box18788_6_gram9_right := by decide +kernel

private def box18788_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram9_left.bind (run row18788Orientation.signs 8 0x61849840908590518540915464534051))).map Grid.toRows)
private def box18788_6_gram10_run0 : Option (Grid 12) := box18788_6_gram10_run0Rows.map Grid.ofRows
private theorem box18788_6_gram10_run0_eq : (box18788_6_gram9_left.bind (run row18788Orientation.signs 8 0x61849840908590518540915464534051)) = box18788_6_gram10_run0 := by decide +kernel

private theorem box18788_6_gram10_run : box18788_6_gram9_left.bind (run row18788Orientation.signs 8 0x61849840908590518540915464534051) = box18788_6_gram10_run0 :=
  box18788_6_gram10_run0_eq

private def box18788_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram10_run0 0 0 3 4 (106116214044388) false).map Grid.toRows)
private def box18788_6_gram10_left : Option (Grid 12) := box18788_6_gram10_leftRows.map Grid.ofRows
private theorem box18788_6_gram10_left_eq : splitChild? row18788Orientation.signs box18788_6_gram10_run0 0 0 3 4 (106116214044388) false = box18788_6_gram10_left := by decide +kernel

private def box18788_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_6_gram10_run0 0 0 3 4 (106116214044388) true).map Grid.toRows)
private def box18788_6_gram10_right : Option (Grid 12) := box18788_6_gram10_rightRows.map Grid.ofRows
private theorem box18788_6_gram10_right_eq : splitChild? row18788Orientation.signs box18788_6_gram10_run0 0 0 3 4 (106116214044388) true = box18788_6_gram10_right := by decide +kernel

private def box18788_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram10_left.bind (run row18788Orientation.signs 32 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a4618460847583718342636453a04265326132603287a176a18541534180314031a921a2403240213032108195438591859184426364532153a64385438143a0436532a34153414031a340))).map Grid.toRows)
private def box18788_6_gram11_run0 : Option (Grid 12) := box18788_6_gram11_run0Rows.map Grid.ofRows
private theorem box18788_6_gram11_run0_eq : (box18788_6_gram10_left.bind (run row18788Orientation.signs 32 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a4618460847583718342636453a04265326132603287a176a18541534180314031a921a2403240213032108195438591859184426364532153a64385438143a0436532a34153414031a340)) = box18788_6_gram11_run0 := by decide +kernel

private def box18788_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram11_run0.bind (run row18788Orientation.signs 29 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a461846084758371834263))).map Grid.toRows)
private def box18788_6_gram11_run32 : Option (Grid 12) := box18788_6_gram11_run32Rows.map Grid.ofRows
private theorem box18788_6_gram11_run32_eq : (box18788_6_gram11_run0.bind (run row18788Orientation.signs 29 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a461846084758371834263)) = box18788_6_gram11_run32 := by decide +kernel

private theorem box18788_6_gram11_run : box18788_6_gram10_left.bind (run row18788Orientation.signs 61 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a4618460847583718342636453a04265326132603287a176a18541534180314031a921a2403240213032108195438591859184426364532153a64385438143a0436532a34153414031a340) = box18788_6_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 29 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a4618460847583718342636453a04265326132603287a176a18541534180314031a921a2403240213032108195438591859184426364532153a64385438143a0436532a34153414031a340 box18788_6_gram11_run0_eq (box18788_6_gram11_run32_eq)

def box18788_6_gram11 : Tree 12 := .close 61 0x215454934293546342636453925393729342653272a1536172613261972163214260a2402130632092a572a5a98521a4618460847583718342636453a04265326132603287a176a18541534180314031a921a2403240213032108195438591859184426364532153a64385438143a0436532a34153414031a340
private theorem box18788_6_gram11_checked : box18788_6_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_6_gram11_run (by decide +kernel)

private def box18788_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram10_right.bind (run row18788Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031))).map Grid.toRows)
private def box18788_6_gram12_run0 : Option (Grid 12) := box18788_6_gram12_run0Rows.map Grid.ofRows
private theorem box18788_6_gram12_run0_eq : (box18788_6_gram10_right.bind (run row18788Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031)) = box18788_6_gram12_run0 := by decide +kernel

private theorem box18788_6_gram12_run : box18788_6_gram10_right.bind (run row18788Orientation.signs 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031) = box18788_6_gram12_run0 :=
  box18788_6_gram12_run0_eq

def box18788_6_gram12 : Tree 12 := .close 19 0x6432326142316321426021306420321061846084426342532153814360325341643142314031
private theorem box18788_6_gram12_checked : box18788_6_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_6_gram12_run (by decide +kernel)

def box18788_6_gram10 : Tree 12 := .split 8 0x61849840908590518540915464534051 3 4 (106116214044388) box18788_6_gram11 box18788_6_gram12
private theorem box18788_6_gram10_checked : box18788_6_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_6_gram10_run box18788_6_gram10_left_eq box18788_6_gram10_right_eq box18788_6_gram11_checked box18788_6_gram12_checked

private def box18788_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram9_right.bind (run row18788Orientation.signs 8 0x32515341213032104385548321535341))).map Grid.toRows)
private def box18788_6_gram13_run0 : Option (Grid 12) := box18788_6_gram13_run0Rows.map Grid.ofRows
private theorem box18788_6_gram13_run0_eq : (box18788_6_gram9_right.bind (run row18788Orientation.signs 8 0x32515341213032104385548321535341)) = box18788_6_gram13_run0 := by decide +kernel

private theorem box18788_6_gram13_run : box18788_6_gram9_right.bind (run row18788Orientation.signs 8 0x32515341213032104385548321535341) = box18788_6_gram13_run0 :=
  box18788_6_gram13_run0_eq

def box18788_6_gram13 : Tree 12 := .close 8 0x32515341213032104385548321535341
private theorem box18788_6_gram13_checked : box18788_6_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_6_gram13_run (by decide +kernel)

def box18788_6_gram9 : Tree 12 := .split 6 0x548398538143a043a3419341 4 5 (154781282219587) box18788_6_gram10 box18788_6_gram13
private theorem box18788_6_gram9_checked : box18788_6_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_6_gram9_run box18788_6_gram9_left_eq box18788_6_gram9_right_eq box18788_6_gram10_checked box18788_6_gram13_checked

private def box18788_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_6_gram8_right.bind (run row18788Orientation.signs 24 0x432142606420431060844253643260324051534164314231503121304310321042532153543240515341543242314031))).map Grid.toRows)
private def box18788_6_gram14_run0 : Option (Grid 12) := box18788_6_gram14_run0Rows.map Grid.ofRows
private theorem box18788_6_gram14_run0_eq : (box18788_6_gram8_right.bind (run row18788Orientation.signs 24 0x432142606420431060844253643260324051534164314231503121304310321042532153543240515341543242314031)) = box18788_6_gram14_run0 := by decide +kernel

private theorem box18788_6_gram14_run : box18788_6_gram8_right.bind (run row18788Orientation.signs 24 0x432142606420431060844253643260324051534164314231503121304310321042532153543240515341543242314031) = box18788_6_gram14_run0 :=
  box18788_6_gram14_run0_eq

def box18788_6_gram14 : Tree 12 := .close 24 0x432142606420431060844253643260324051534164314231503121304310321042532153543240515341543242314031
private theorem box18788_6_gram14_checked : box18788_6_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_6_gram14_run (by decide +kernel)

def box18788_6_gram8 : Tree 12 := .split 19 0xa052a25461322130321021534231502121303210425321532130321043852153915221304210 3 4 (139535454191940) box18788_6_gram9 box18788_6_gram14
private theorem box18788_6_gram8_checked : box18788_6_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_6_gram8_run box18788_6_gram8_left_eq box18788_6_gram8_right_eq box18788_6_gram9_checked box18788_6_gram14_checked

def box18788_6_gram0 : Tree 12 := .split 13 0x6152653232102153213032102153213032106153215321303210 4 5 (115447380884958) box18788_6_gram1 box18788_6_gram8
private theorem box18788_6_gram0_checked : box18788_6_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_6_start = true :=
  Tree.checkToFrom_split_eq box18788_6_gram0_run box18788_6_gram0_left_eq box18788_6_gram0_right_eq box18788_6_gram1_checked box18788_6_gram8_checked

def box18788_6 : CoherenceTree 12 := .box box18788_6_gram0

theorem box18788_6_checked : box18788_6.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18788_6_gram0)
    box18788_6_start_eq box18788_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
