module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box09.Bounds

/-! # Gram checks for row 20987 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram0_left.bind (run row20987Orientation.signs 13 0x5410502121303210b07321532130321021532130321021532130))).map Grid.toRows)
private def box20987_9_gram1_run0 : Option (Grid 12) := box20987_9_gram1_run0Rows.map Grid.ofRows
private theorem box20987_9_gram1_run0_eq : (box20987_9_gram0_left.bind (run row20987Orientation.signs 13 0x5410502121303210b07321532130321021532130321021532130)) = box20987_9_gram1_run0 := by decide +kernel

private theorem box20987_9_gram1_run : box20987_9_gram0_left.bind (run row20987Orientation.signs 13 0x5410502121303210b07321532130321021532130321021532130) = box20987_9_gram1_run0 :=
  box20987_9_gram1_run0_eq

private def box20987_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram1_run0 0 0 0 11 (-4762733164017) false).map Grid.toRows)
private def box20987_9_gram1_left : Option (Grid 12) := box20987_9_gram1_leftRows.map Grid.ofRows
private theorem box20987_9_gram1_left_eq : splitChild? row20987Orientation.signs box20987_9_gram1_run0 0 0 0 11 (-4762733164017) false = box20987_9_gram1_left := by decide +kernel

private def box20987_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram1_run0 0 0 0 11 (-4762733164017) true).map Grid.toRows)
private def box20987_9_gram1_right : Option (Grid 12) := box20987_9_gram1_rightRows.map Grid.ofRows
private theorem box20987_9_gram1_right_eq : splitChild? row20987Orientation.signs box20987_9_gram1_run0 0 0 0 11 (-4762733164017) true = box20987_9_gram1_right := by decide +kernel

private def box20987_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_9_gram2_run0 : Option (Grid 12) := box20987_9_gram2_run0Rows.map Grid.ofRows
private theorem box20987_9_gram2_run0_eq : (box20987_9_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_9_gram2_run0 := by decide +kernel

private theorem box20987_9_gram2_run : box20987_9_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_9_gram2_run0 :=
  box20987_9_gram2_run0_eq

def box20987_9_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_9_gram2_checked : box20987_9_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram2_run (by decide +kernel)

private theorem box20987_9_gram3_run : box20987_9_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_9_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_9_gram1_right

private def box20987_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram1_right 0 0 0 7 (79193942811275) false).map Grid.toRows)
private def box20987_9_gram3_left : Option (Grid 12) := box20987_9_gram3_leftRows.map Grid.ofRows
private theorem box20987_9_gram3_left_eq : splitChild? row20987Orientation.signs box20987_9_gram1_right 0 0 0 7 (79193942811275) false = box20987_9_gram3_left := by decide +kernel

private def box20987_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram1_right 0 0 0 7 (79193942811275) true).map Grid.toRows)
private def box20987_9_gram3_right : Option (Grid 12) := box20987_9_gram3_rightRows.map Grid.ofRows
private theorem box20987_9_gram3_right_eq : splitChild? row20987Orientation.signs box20987_9_gram1_right 0 0 0 7 (79193942811275) true = box20987_9_gram3_right := by decide +kernel

private def box20987_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_9_gram4_run0 : Option (Grid 12) := box20987_9_gram4_run0Rows.map Grid.ofRows
private theorem box20987_9_gram4_run0_eq : (box20987_9_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_9_gram4_run0 := by decide +kernel

private theorem box20987_9_gram4_run : box20987_9_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_9_gram4_run0 :=
  box20987_9_gram4_run0_eq

def box20987_9_gram4 : Tree 12 := .close 3 0x754154707130
private theorem box20987_9_gram4_checked : box20987_9_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram4_run (by decide +kernel)

private def box20987_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram3_right.bind (run row20987Orientation.signs 3 0x7364b6727640))).map Grid.toRows)
private def box20987_9_gram5_run0 : Option (Grid 12) := box20987_9_gram5_run0Rows.map Grid.ofRows
private theorem box20987_9_gram5_run0_eq : (box20987_9_gram3_right.bind (run row20987Orientation.signs 3 0x7364b6727640)) = box20987_9_gram5_run0 := by decide +kernel

private theorem box20987_9_gram5_run : box20987_9_gram3_right.bind (run row20987Orientation.signs 3 0x7364b6727640) = box20987_9_gram5_run0 :=
  box20987_9_gram5_run0_eq

private def box20987_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram5_run0 0 0 0 11 (30611411042894) false).map Grid.toRows)
private def box20987_9_gram5_left : Option (Grid 12) := box20987_9_gram5_leftRows.map Grid.ofRows
private theorem box20987_9_gram5_left_eq : splitChild? row20987Orientation.signs box20987_9_gram5_run0 0 0 0 11 (30611411042894) false = box20987_9_gram5_left := by decide +kernel

private def box20987_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram5_run0 0 0 0 11 (30611411042894) true).map Grid.toRows)
private def box20987_9_gram5_right : Option (Grid 12) := box20987_9_gram5_rightRows.map Grid.ofRows
private theorem box20987_9_gram5_right_eq : splitChild? row20987Orientation.signs box20987_9_gram5_run0 0 0 0 11 (30611411042894) true = box20987_9_gram5_right := by decide +kernel

private def box20987_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram5_left.bind (run row20987Orientation.signs 7 0x70b3b340b130b475b370b540b430))).map Grid.toRows)
private def box20987_9_gram6_run0 : Option (Grid 12) := box20987_9_gram6_run0Rows.map Grid.ofRows
private theorem box20987_9_gram6_run0_eq : (box20987_9_gram5_left.bind (run row20987Orientation.signs 7 0x70b3b340b130b475b370b540b430)) = box20987_9_gram6_run0 := by decide +kernel

private theorem box20987_9_gram6_run : box20987_9_gram5_left.bind (run row20987Orientation.signs 7 0x70b3b340b130b475b370b540b430) = box20987_9_gram6_run0 :=
  box20987_9_gram6_run0_eq

private def box20987_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram6_run0 0 0 0 7 (104820122392472) false).map Grid.toRows)
private def box20987_9_gram6_left : Option (Grid 12) := box20987_9_gram6_leftRows.map Grid.ofRows
private theorem box20987_9_gram6_left_eq : splitChild? row20987Orientation.signs box20987_9_gram6_run0 0 0 0 7 (104820122392472) false = box20987_9_gram6_left := by decide +kernel

private def box20987_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram6_run0 0 0 0 7 (104820122392472) true).map Grid.toRows)
private def box20987_9_gram6_right : Option (Grid 12) := box20987_9_gram6_rightRows.map Grid.ofRows
private theorem box20987_9_gram6_right_eq : splitChild? row20987Orientation.signs box20987_9_gram6_run0 0 0 0 7 (104820122392472) true = box20987_9_gram6_right := by decide +kernel

private def box20987_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram6_left.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b573605294b190515341504187b084b0657054707640b5407540b140541093b891b5947591756574507480b3b57360525471537175416570b470b3707640734071407130))).map Grid.toRows)
private def box20987_9_gram7_run0 : Option (Grid 12) := box20987_9_gram7_run0Rows.map Grid.ofRows
private theorem box20987_9_gram7_run0_eq : (box20987_9_gram6_left.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b573605294b190515341504187b084b0657054707640b5407540b140541093b891b5947591756574507480b3b57360525471537175416570b470b3707640734071407130)) = box20987_9_gram7_run0 := by decide +kernel

private def box20987_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram7_run0.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b5736052))).map Grid.toRows)
private def box20987_9_gram7_run32 : Option (Grid 12) := box20987_9_gram7_run32Rows.map Grid.ofRows
private theorem box20987_9_gram7_run32_eq : (box20987_9_gram7_run0.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b5736052)) = box20987_9_gram7_run32 := by decide +kernel

private def box20987_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram7_run32.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba6392534253))).map Grid.toRows)
private def box20987_9_gram7_run64 : Option (Grid 12) := box20987_9_gram7_run64Rows.map Grid.ofRows
private theorem box20987_9_gram7_run64_eq : (box20987_9_gram7_run32.bind (run row20987Orientation.signs 32 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba6392534253)) = box20987_9_gram7_run64 := by decide +kernel

private def box20987_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram7_run64.bind (run row20987Orientation.signs 1 0xa853))).map Grid.toRows)
private def box20987_9_gram7_run96 : Option (Grid 12) := box20987_9_gram7_run96Rows.map Grid.ofRows
private theorem box20987_9_gram7_run96_eq : (box20987_9_gram7_run64.bind (run row20987Orientation.signs 1 0xa853)) = box20987_9_gram7_run96 := by decide +kernel

private theorem box20987_9_gram7_run : box20987_9_gram6_left.bind (run row20987Orientation.signs 97 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b573605294b190515341504187b084b0657054707640b5407540b140541093b891b5947591756574507480b3b57360525471537175416570b470b3707640734071407130) = box20987_9_gram7_run96 :=
  run_from_eq row20987Orientation.signs 32 65 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b573605294b190515341504187b084b0657054707640b5407540b140541093b891b5947591756574507480b3b57360525471537175416570b470b3707640734071407130 box20987_9_gram7_run0_eq (run_from_eq row20987Orientation.signs 32 33 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b5736052 box20987_9_gram7_run32_eq (run_from_eq row20987Orientation.signs 32 1 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba6392534253 box20987_9_gram7_run64_eq (box20987_9_gram7_run96_eq)))

def box20987_9_gram7 : Tree 12 := .close 97 0xa853a543a492a35294b092704270327085408430a5b985b953b980b993b890b7b597b497a296987596759475907565747354705497b387b392b3b273ba63925342536543637298718571537193b0b6905470b370937032709360b64096407640b54085406340714090b797b594b591b5b475927550747354715490547054b573605294b190515341504187b084b0657054707640b5407540b140541093b891b5947591756574507480b3b57360525471537175416570b470b3707640734071407130
private theorem box20987_9_gram7_checked : box20987_9_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram7_run (by decide +kernel)

private def box20987_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram6_right.bind (run row20987Orientation.signs 19 0x75b99753b5327532537132b0b2707140713093b893b797b570b3b573b073753273b0b3703270))).map Grid.toRows)
private def box20987_9_gram8_run0 : Option (Grid 12) := box20987_9_gram8_run0Rows.map Grid.ofRows
private theorem box20987_9_gram8_run0_eq : (box20987_9_gram6_right.bind (run row20987Orientation.signs 19 0x75b99753b5327532537132b0b2707140713093b893b797b570b3b573b073753273b0b3703270)) = box20987_9_gram8_run0 := by decide +kernel

private theorem box20987_9_gram8_run : box20987_9_gram6_right.bind (run row20987Orientation.signs 19 0x75b99753b5327532537132b0b2707140713093b893b797b570b3b573b073753273b0b3703270) = box20987_9_gram8_run0 :=
  box20987_9_gram8_run0_eq

def box20987_9_gram8 : Tree 12 := .close 19 0x75b99753b5327532537132b0b2707140713093b893b797b570b3b573b073753273b0b3703270
private theorem box20987_9_gram8_checked : box20987_9_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram8_run (by decide +kernel)

def box20987_9_gram6 : Tree 12 := .split 7 0x70b3b340b130b475b370b540b430 0 7 (104820122392472) box20987_9_gram7 box20987_9_gram8
private theorem box20987_9_gram6_checked : box20987_9_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram6_run box20987_9_gram6_left_eq box20987_9_gram6_right_eq box20987_9_gram7_checked box20987_9_gram8_checked

private def box20987_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram5_right.bind (run row20987Orientation.signs 1 0xb430))).map Grid.toRows)
private def box20987_9_gram9_run0 : Option (Grid 12) := box20987_9_gram9_run0Rows.map Grid.ofRows
private theorem box20987_9_gram9_run0_eq : (box20987_9_gram5_right.bind (run row20987Orientation.signs 1 0xb430)) = box20987_9_gram9_run0 := by decide +kernel

private theorem box20987_9_gram9_run : box20987_9_gram5_right.bind (run row20987Orientation.signs 1 0xb430) = box20987_9_gram9_run0 :=
  box20987_9_gram9_run0_eq

private def box20987_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram9_run0 0 0 0 7 (105003466240864) false).map Grid.toRows)
private def box20987_9_gram9_left : Option (Grid 12) := box20987_9_gram9_leftRows.map Grid.ofRows
private theorem box20987_9_gram9_left_eq : splitChild? row20987Orientation.signs box20987_9_gram9_run0 0 0 0 7 (105003466240864) false = box20987_9_gram9_left := by decide +kernel

private def box20987_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram9_run0 0 0 0 7 (105003466240864) true).map Grid.toRows)
private def box20987_9_gram9_right : Option (Grid 12) := box20987_9_gram9_rightRows.map Grid.ofRows
private theorem box20987_9_gram9_right_eq : splitChild? row20987Orientation.signs box20987_9_gram9_run0 0 0 0 7 (105003466240864) true = box20987_9_gram9_right := by decide +kernel

private def box20987_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram9_left.bind (run row20987Orientation.signs 32 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b3703270714093b797b591b59175b5746574507473547154705487b35341504154707640b5407540b340b140b130541050746052547175416570b470b3707640734071407130))).map Grid.toRows)
private def box20987_9_gram10_run0 : Option (Grid 12) := box20987_9_gram10_run0Rows.map Grid.ofRows
private theorem box20987_9_gram10_run0_eq : (box20987_9_gram9_left.bind (run row20987Orientation.signs 32 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b3703270714093b797b591b59175b5746574507473547154705487b35341504154707640b5407540b340b140b130541050746052547175416570b470b3707640734071407130)) = box20987_9_gram10_run0 := by decide +kernel

private def box20987_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram10_run0.bind (run row20987Orientation.signs 32 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b37032707140))).map Grid.toRows)
private def box20987_9_gram10_run32 : Option (Grid 12) := box20987_9_gram10_run32Rows.map Grid.ofRows
private theorem box20987_9_gram10_run32_eq : (box20987_9_gram10_run0.bind (run row20987Orientation.signs 32 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b37032707140)) = box20987_9_gram10_run32 := by decide +kernel

private def box20987_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram10_run32.bind (run row20987Orientation.signs 18 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b3857397539453))).map Grid.toRows)
private def box20987_9_gram10_run64 : Option (Grid 12) := box20987_9_gram10_run64Rows.map Grid.ofRows
private theorem box20987_9_gram10_run64_eq : (box20987_9_gram10_run32.bind (run row20987Orientation.signs 18 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b3857397539453)) = box20987_9_gram10_run64 := by decide +kernel

private theorem box20987_9_gram10_run : box20987_9_gram9_left.bind (run row20987Orientation.signs 82 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b3703270714093b797b591b59175b5746574507473547154705487b35341504154707640b5407540b340b140b130541050746052547175416570b470b3707640734071407130) = box20987_9_gram10_run64 :=
  run_from_eq row20987Orientation.signs 32 50 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b3703270714093b797b591b59175b5746574507473547154705487b35341504154707640b5407540b340b140b130541050746052547175416570b470b3707640734071407130 box20987_9_gram10_run0_eq (run_from_eq row20987Orientation.signs 32 18 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b37032707140 box20987_9_gram10_run32_eq (box20987_9_gram10_run64_eq))

def box20987_9_gram10 : Tree 12 := .close 82 0x938798a687b596b586b593b5b385b37585b4b594657498548754735497b38573975394538453654363725371b670b47054707640b5406340714085b993b894b59675b47594759375b57473547154705487b36052987196715371b4705470b3703270714093b797b591b59175b5746574507473547154705487b35341504154707640b5407540b340b140b130541050746052547175416570b470b3707640734071407130
private theorem box20987_9_gram10_checked : box20987_9_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram10_run (by decide +kernel)

private def box20987_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram9_right.bind (run row20987Orientation.signs 4 0xb370a76270327640))).map Grid.toRows)
private def box20987_9_gram11_run0 : Option (Grid 12) := box20987_9_gram11_run0Rows.map Grid.ofRows
private theorem box20987_9_gram11_run0_eq : (box20987_9_gram9_right.bind (run row20987Orientation.signs 4 0xb370a76270327640)) = box20987_9_gram11_run0 := by decide +kernel

private theorem box20987_9_gram11_run : box20987_9_gram9_right.bind (run row20987Orientation.signs 4 0xb370a76270327640) = box20987_9_gram11_run0 :=
  box20987_9_gram11_run0_eq

private def box20987_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram11_run0 0 0 0 11 (48298483146349) false).map Grid.toRows)
private def box20987_9_gram11_left : Option (Grid 12) := box20987_9_gram11_leftRows.map Grid.ofRows
private theorem box20987_9_gram11_left_eq : splitChild? row20987Orientation.signs box20987_9_gram11_run0 0 0 0 11 (48298483146349) false = box20987_9_gram11_left := by decide +kernel

private def box20987_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram11_run0 0 0 0 11 (48298483146349) true).map Grid.toRows)
private def box20987_9_gram11_right : Option (Grid 12) := box20987_9_gram11_rightRows.map Grid.ofRows
private theorem box20987_9_gram11_right_eq : splitChild? row20987Orientation.signs box20987_9_gram11_run0 0 0 0 11 (48298483146349) true = box20987_9_gram11_right := by decide +kernel

private def box20987_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram11_left.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640764063407140b1302130a5b991b59175736484b380b38073ba636072b532753232b0b370b270b64076407340634060727132703232b0b470b370b270b430b130))).map Grid.toRows)
private def box20987_9_gram12_run0 : Option (Grid 12) := box20987_9_gram12_run0Rows.map Grid.ofRows
private theorem box20987_9_gram12_run0_eq : (box20987_9_gram11_left.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640764063407140b1302130a5b991b59175736484b380b38073ba636072b532753232b0b370b270b64076407340634060727132703232b0b470b370b270b430b130)) = box20987_9_gram12_run0 := by decide +kernel

private def box20987_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram12_run0.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640))).map Grid.toRows)
private def box20987_9_gram12_run32 : Option (Grid 12) := box20987_9_gram12_run32Rows.map Grid.ofRows
private theorem box20987_9_gram12_run32_eq : (box20987_9_gram12_run0.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640)) = box20987_9_gram12_run32 := by decide +kernel

private def box20987_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram12_run32.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072))).map Grid.toRows)
private def box20987_9_gram12_run64 : Option (Grid 12) := box20987_9_gram12_run64Rows.map Grid.ofRows
private theorem box20987_9_gram12_run64_eq : (box20987_9_gram12_run32.bind (run row20987Orientation.signs 32 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072)) = box20987_9_gram12_run64 := by decide +kernel

private def box20987_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram12_run64.bind (run row20987Orientation.signs 8 0x73a5a785a764736487b3a583a4638532))).map Grid.toRows)
private def box20987_9_gram12_run96 : Option (Grid 12) := box20987_9_gram12_run96Rows.map Grid.ofRows
private theorem box20987_9_gram12_run96_eq : (box20987_9_gram12_run64.bind (run row20987Orientation.signs 8 0x73a5a785a764736487b3a583a4638532)) = box20987_9_gram12_run96 := by decide +kernel

private theorem box20987_9_gram12_run : box20987_9_gram11_left.bind (run row20987Orientation.signs 104 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640764063407140b1302130a5b991b59175736484b380b38073ba636072b532753232b0b370b270b64076407340634060727132703232b0b470b370b270b430b130) = box20987_9_gram12_run96 :=
  run_from_eq row20987Orientation.signs 32 72 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640764063407140b1302130a5b991b59175736484b380b38073ba636072b532753232b0b370b270b64076407340634060727132703232b0b470b370b270b430b130 box20987_9_gram12_run0_eq (run_from_eq row20987Orientation.signs 32 40 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640 box20987_9_gram12_run32_eq (run_from_eq row20987Orientation.signs 32 8 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072 box20987_9_gram12_run64_eq (box20987_9_gram12_run96_eq)))

def box20987_9_gram12 : Tree 12 := .close 104 0x73a5a785a764736487b3a583a4638532a5b985b9a485a375b5738273ba6387538453b532853275329871a76182b032b0b640764063405410a5b985b9a1b991b5a795a37591757364b5738273ba636072b532753297b19871502187b0b370b270b6407640634071406140a5b991b5a795a3759175736487b3a783b57321738073ba63607275327132703297b187b0b640764063407140b1302130a5b991b59175736484b380b38073ba636072b532753232b0b370b270b64076407340634060727132703232b0b470b370b270b430b130
private theorem box20987_9_gram12_checked : box20987_9_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram12_run (by decide +kernel)

private def box20987_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram11_right.bind (run row20987Orientation.signs 32 0x97b191b59175714087b3b573b53275327132b1302130736476406340607276406072703232b0b370b27076406072703232b0b370b27076406072703232b0b270))).map Grid.toRows)
private def box20987_9_gram13_run0 : Option (Grid 12) := box20987_9_gram13_run0Rows.map Grid.ofRows
private theorem box20987_9_gram13_run0_eq : (box20987_9_gram11_right.bind (run row20987Orientation.signs 32 0x97b191b59175714087b3b573b53275327132b1302130736476406340607276406072703232b0b370b27076406072703232b0b370b27076406072703232b0b270)) = box20987_9_gram13_run0 := by decide +kernel

private theorem box20987_9_gram13_run : box20987_9_gram11_right.bind (run row20987Orientation.signs 32 0x97b191b59175714087b3b573b53275327132b1302130736476406340607276406072703232b0b370b27076406072703232b0b370b27076406072703232b0b270) = box20987_9_gram13_run0 :=
  box20987_9_gram13_run0_eq

private def box20987_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram13_run0 0 0 0 7 (116294072020965) false).map Grid.toRows)
private def box20987_9_gram13_left : Option (Grid 12) := box20987_9_gram13_leftRows.map Grid.ofRows
private theorem box20987_9_gram13_left_eq : splitChild? row20987Orientation.signs box20987_9_gram13_run0 0 0 0 7 (116294072020965) false = box20987_9_gram13_left := by decide +kernel

private def box20987_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram13_run0 0 0 0 7 (116294072020965) true).map Grid.toRows)
private def box20987_9_gram13_right : Option (Grid 12) := box20987_9_gram13_rightRows.map Grid.ofRows
private theorem box20987_9_gram13_right_eq : splitChild? row20987Orientation.signs box20987_9_gram13_run0 0 0 0 7 (116294072020965) true = box20987_9_gram13_right := by decide +kernel

private def box20987_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram13_left.bind (run row20987Orientation.signs 32 0x93b7b3959375736497b39753b5327532937153717640b340634093b891b5917593b47364b573b2736072b53297b194b19871537132b0b470b370b270764073407140))).map Grid.toRows)
private def box20987_9_gram14_run0 : Option (Grid 12) := box20987_9_gram14_run0Rows.map Grid.ofRows
private theorem box20987_9_gram14_run0_eq : (box20987_9_gram13_left.bind (run row20987Orientation.signs 32 0x93b7b3959375736497b39753b5327532937153717640b340634093b891b5917593b47364b573b2736072b53297b194b19871537132b0b470b370b270764073407140)) = box20987_9_gram14_run0 := by decide +kernel

private def box20987_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram14_run0.bind (run row20987Orientation.signs 1 0x93b7))).map Grid.toRows)
private def box20987_9_gram14_run32 : Option (Grid 12) := box20987_9_gram14_run32Rows.map Grid.ofRows
private theorem box20987_9_gram14_run32_eq : (box20987_9_gram14_run0.bind (run row20987Orientation.signs 1 0x93b7)) = box20987_9_gram14_run32 := by decide +kernel

private theorem box20987_9_gram14_run : box20987_9_gram13_left.bind (run row20987Orientation.signs 33 0x93b7b3959375736497b39753b5327532937153717640b340634093b891b5917593b47364b573b2736072b53297b194b19871537132b0b470b370b270764073407140) = box20987_9_gram14_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0x93b7b3959375736497b39753b5327532937153717640b340634093b891b5917593b47364b573b2736072b53297b194b19871537132b0b470b370b270764073407140 box20987_9_gram14_run0_eq (box20987_9_gram14_run32_eq)

def box20987_9_gram14 : Tree 12 := .close 33 0x93b7b3959375736497b39753b5327532937153717640b340634093b891b5917593b47364b573b2736072b53297b194b19871537132b0b470b370b270764073407140
private theorem box20987_9_gram14_checked : box20987_9_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram14_run (by decide +kernel)

private def box20987_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram13_right.bind (run row20987Orientation.signs 32 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b193715371934132b0b670b370b2707640634071406140b1302130a5b985b993b894b791b594759275917587b36072b532753270329871537132b0b470b370b270764071407320))).map Grid.toRows)
private def box20987_9_gram15_run0 : Option (Grid 12) := box20987_9_gram15_run0Rows.map Grid.ofRows
private theorem box20987_9_gram15_run0_eq : (box20987_9_gram13_right.bind (run row20987Orientation.signs 32 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b193715371934132b0b670b370b2707640634071406140b1302130a5b985b993b894b791b594759275917587b36072b532753270329871537132b0b470b370b270764071407320)) = box20987_9_gram15_run0 := by decide +kernel

private def box20987_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram15_run0.bind (run row20987Orientation.signs 32 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b1937153719341))).map Grid.toRows)
private def box20987_9_gram15_run32 : Option (Grid 12) := box20987_9_gram15_run32Rows.map Grid.ofRows
private theorem box20987_9_gram15_run32_eq : (box20987_9_gram15_run0.bind (run row20987Orientation.signs 32 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b1937153719341)) = box20987_9_gram15_run32 := by decide +kernel

private def box20987_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram15_run32.bind (run row20987Orientation.signs 18 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b9))).map Grid.toRows)
private def box20987_9_gram15_run64 : Option (Grid 12) := box20987_9_gram15_run64Rows.map Grid.ofRows
private theorem box20987_9_gram15_run64_eq : (box20987_9_gram15_run32.bind (run row20987Orientation.signs 18 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b9)) = box20987_9_gram15_run64 := by decide +kernel

private theorem box20987_9_gram15_run : box20987_9_gram13_right.bind (run row20987Orientation.signs 82 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b193715371934132b0b670b370b2707640634071406140b1302130a5b985b993b894b791b594759275917587b36072b532753270329871537132b0b470b370b270764071407320) = box20987_9_gram15_run64 :=
  run_from_eq row20987Orientation.signs 32 50 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b193715371934132b0b670b370b2707640634071406140b1302130a5b985b993b894b791b594759275917587b36072b532753270329871537132b0b470b370b270764071407320 box20987_9_gram15_run0_eq (run_from_eq row20987Orientation.signs 32 18 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b1937153719341 box20987_9_gram15_run32_eq (box20987_9_gram15_run64_eq))

def box20987_9_gram15 : Tree 12 := .close 82 0xa975a75497b3a783a583a4638753a392b38285327532a28153718251543182b0a5b985b953b9a1b980b993b8ba9890b7b5979875a375937591759075a16497b387b392b390b380b3a783857391732173ba63a46387539253b532753297b193715371934132b0b670b370b2707640634071406140b1302130a5b985b993b894b791b594759275917587b36072b532753270329871537132b0b470b370b270764071407320
private theorem box20987_9_gram15_checked : box20987_9_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram15_run (by decide +kernel)

def box20987_9_gram13 : Tree 12 := .split 32 0x97b191b59175714087b3b573b53275327132b1302130736476406340607276406072703232b0b370b27076406072703232b0b370b27076406072703232b0b270 0 7 (116294072020965) box20987_9_gram14 box20987_9_gram15
private theorem box20987_9_gram13_checked : box20987_9_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram13_run box20987_9_gram13_left_eq box20987_9_gram13_right_eq box20987_9_gram14_checked box20987_9_gram15_checked

def box20987_9_gram11 : Tree 12 := .split 4 0xb370a76270327640 0 11 (48298483146349) box20987_9_gram12 box20987_9_gram13
private theorem box20987_9_gram11_checked : box20987_9_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram11_run box20987_9_gram11_left_eq box20987_9_gram11_right_eq box20987_9_gram12_checked box20987_9_gram13_checked

def box20987_9_gram9 : Tree 12 := .split 1 0xb430 0 7 (105003466240864) box20987_9_gram10 box20987_9_gram11
private theorem box20987_9_gram9_checked : box20987_9_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram9_run box20987_9_gram9_left_eq box20987_9_gram9_right_eq box20987_9_gram10_checked box20987_9_gram11_checked

def box20987_9_gram5 : Tree 12 := .split 3 0x7364b6727640 0 11 (30611411042894) box20987_9_gram6 box20987_9_gram9
private theorem box20987_9_gram5_checked : box20987_9_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram5_run box20987_9_gram5_left_eq box20987_9_gram5_right_eq box20987_9_gram6_checked box20987_9_gram9_checked

def box20987_9_gram3 : Tree 12 := .split 0 0x0 0 7 (79193942811275) box20987_9_gram4 box20987_9_gram5
private theorem box20987_9_gram3_checked : box20987_9_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram3_run box20987_9_gram3_left_eq box20987_9_gram3_right_eq box20987_9_gram4_checked box20987_9_gram5_checked

def box20987_9_gram1 : Tree 12 := .split 13 0x5410502121303210b07321532130321021532130321021532130 0 11 (-4762733164017) box20987_9_gram2 box20987_9_gram3
theorem box20987_9_gram1_checked : box20987_9_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram1_run box20987_9_gram1_left_eq box20987_9_gram1_right_eq box20987_9_gram2_checked box20987_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
