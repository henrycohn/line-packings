module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23973_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23973_7_start : Option (Grid 12) := box23973_7_startRows.map Grid.ofRows
private theorem box23973_7_start_eq : (some (angleStart row23973Pattern row23973Cuts (206373934487043, 206743370393976))) = box23973_7_start := by decide +kernel

private def box23973_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_start.bind (run row23973Orientation.signs 28 0x324042534051432150213240214021304253405143215021324021304253432132404253213032104321213032104251b041214021303210))).map Grid.toRows)
private def box23973_7_gram0_run0 : Option (Grid 12) := box23973_7_gram0_run0Rows.map Grid.ofRows
private theorem box23973_7_gram0_run0_eq : (box23973_7_start.bind (run row23973Orientation.signs 28 0x324042534051432150213240214021304253405143215021324021304253432132404253213032104321213032104251b041214021303210)) = box23973_7_gram0_run0 := by decide +kernel

private theorem box23973_7_gram0_run : box23973_7_start.bind (run row23973Orientation.signs 28 0x324042534051432150213240214021304253405143215021324021304253432132404253213032104321213032104251b041214021303210) = box23973_7_gram0_run0 :=
  box23973_7_gram0_run0_eq

private def box23973_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram0_run0 0 0 0 7 (156285643198738) false).map Grid.toRows)
private def box23973_7_gram0_left : Option (Grid 12) := box23973_7_gram0_leftRows.map Grid.ofRows
private theorem box23973_7_gram0_left_eq : splitChild? row23973Orientation.signs box23973_7_gram0_run0 0 0 0 7 (156285643198738) false = box23973_7_gram0_left := by decide +kernel

private def box23973_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram0_run0 0 0 0 7 (156285643198738) true).map Grid.toRows)
private def box23973_7_gram0_right : Option (Grid 12) := box23973_7_gram0_rightRows.map Grid.ofRows
private theorem box23973_7_gram0_right_eq : splitChild? row23973Orientation.signs box23973_7_gram0_run0 0 0 0 7 (156285643198738) true = box23973_7_gram0_right := by decide +kernel

private def box23973_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram0_left.bind (run row23973Orientation.signs 32 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140213071a4ba74425332407432b78140514321502121402130a17571a4a6934253a1436352654232407120a3756342753274327032405143215021214021307320))).map Grid.toRows)
private def box23973_7_gram1_run0 : Option (Grid 12) := box23973_7_gram1_run0Rows.map Grid.ofRows
private theorem box23973_7_gram1_run0_eq : (box23973_7_gram0_left.bind (run row23973Orientation.signs 32 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140213071a4ba74425332407432b78140514321502121402130a17571a4a6934253a1436352654232407120a3756342753274327032405143215021214021307320)) = box23973_7_gram1_run0 := by decide +kernel

private def box23973_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram1_run0.bind (run row23973Orientation.signs 22 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140))).map Grid.toRows)
private def box23973_7_gram1_run32 : Option (Grid 12) := box23973_7_gram1_run32Rows.map Grid.ofRows
private theorem box23973_7_gram1_run32_eq : (box23973_7_gram1_run0.bind (run row23973Orientation.signs 22 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140)) = box23973_7_gram1_run32 := by decide +kernel

private theorem box23973_7_gram1_run : box23973_7_gram0_left.bind (run row23973Orientation.signs 54 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140213071a4ba74425332407432b78140514321502121402130a17571a4a6934253a1436352654232407120a3756342753274327032405143215021214021307320) = box23973_7_gram1_run32 :=
  run_from_eq row23973Orientation.signs 32 22 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140213071a4ba74425332407432b78140514321502121402130a17571a4a6934253a1436352654232407120a3756342753274327032405143215021214021307320 box23973_7_gram1_run0_eq (box23973_7_gram1_run32_eq)

private def box23973_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram1_run32 0 0 1 2 (77756585380853) false).map Grid.toRows)
private def box23973_7_gram1_left : Option (Grid 12) := box23973_7_gram1_leftRows.map Grid.ofRows
private theorem box23973_7_gram1_left_eq : splitChild? row23973Orientation.signs box23973_7_gram1_run32 0 0 1 2 (77756585380853) false = box23973_7_gram1_left := by decide +kernel

private def box23973_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram1_run32 0 0 1 2 (77756585380853) true).map Grid.toRows)
private def box23973_7_gram1_right : Option (Grid 12) := box23973_7_gram1_rightRows.map Grid.ofRows
private theorem box23973_7_gram1_right_eq : splitChild? row23973Orientation.signs box23973_7_gram1_run32 0 0 1 2 (77756585380853) true = box23973_7_gram1_right := by decide +kernel

private def box23973_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram1_left.bind (run row23973Orientation.signs 32 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b083904397a276a2a372a072956263526542b342a241a041923194a064a0a690b354b254a05442532153a2439243a1439143a0728032b5718271a2415321432150214021))).map Grid.toRows)
private def box23973_7_gram2_run0 : Option (Grid 12) := box23973_7_gram2_run0Rows.map Grid.ofRows
private theorem box23973_7_gram2_run0_eq : (box23973_7_gram1_left.bind (run row23973Orientation.signs 32 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b083904397a276a2a372a072956263526542b342a241a041923194a064a0a690b354b254a05442532153a2439243a1439143a0728032b5718271a2415321432150214021)) = box23973_7_gram2_run0 := by decide +kernel

private def box23973_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram2_run0.bind (run row23973Orientation.signs 16 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b0839043))).map Grid.toRows)
private def box23973_7_gram2_run32 : Option (Grid 12) := box23973_7_gram2_run32Rows.map Grid.ofRows
private theorem box23973_7_gram2_run32_eq : (box23973_7_gram2_run0.bind (run row23973Orientation.signs 16 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b0839043)) = box23973_7_gram2_run32 := by decide +kernel

private theorem box23973_7_gram2_run : box23973_7_gram1_left.bind (run row23973Orientation.signs 48 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b083904397a276a2a372a072956263526542b342a241a041923194a064a0a690b354b254a05442532153a2439243a1439143a0728032b5718271a2415321432150214021) = box23973_7_gram2_run32 :=
  run_from_eq row23973Orientation.signs 32 16 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b083904397a276a2a372a072956263526542b342a241a041923194a064a0a690b354b254a05442532153a2439243a1439143a0728032b5718271a2415321432150214021 box23973_7_gram2_run0_eq (box23973_7_gram2_run32_eq)

def box23973_7_gram2 : Tree 12 := .close 48 0xa0646493a043a07260727062634264b094a064a0a690769097a5a395b083904397a276a2a372a072956263526542b342a241a041923194a064a0a690b354b254a05442532153a2439243a1439143a0728032b5718271a2415321432150214021
private theorem box23973_7_gram2_checked : box23973_7_gram2.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box23973_7_gram2_run (by decide +kernel)

private def box23973_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram1_right.bind (run row23973Orientation.signs 32 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a69073402130425392439043a07274327032a0b1a24194a0ba403240a174b0834253a243a372a072b342a04274328032537182714051b241a2419431432150217120))).map Grid.toRows)
private def box23973_7_gram3_run0 : Option (Grid 12) := box23973_7_gram3_run0Rows.map Grid.ofRows
private theorem box23973_7_gram3_run0_eq : (box23973_7_gram1_right.bind (run row23973Orientation.signs 32 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a69073402130425392439043a07274327032a0b1a24194a0ba403240a174b0834253a243a372a072b342a04274328032537182714051b241a2419431432150217120)) = box23973_7_gram3_run0 := by decide +kernel

private def box23973_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram3_run0.bind (run row23973Orientation.signs 19 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a690))).map Grid.toRows)
private def box23973_7_gram3_run32 : Option (Grid 12) := box23973_7_gram3_run32Rows.map Grid.ofRows
private theorem box23973_7_gram3_run32_eq : (box23973_7_gram3_run0.bind (run row23973Orientation.signs 19 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a690)) = box23973_7_gram3_run32 := by decide +kernel

private theorem box23973_7_gram3_run : box23973_7_gram1_right.bind (run row23973Orientation.signs 51 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a69073402130425392439043a07274327032a0b1a24194a0ba403240a174b0834253a243a372a072b342a04274328032537182714051b241a2419431432150217120) = box23973_7_gram3_run32 :=
  run_from_eq row23973Orientation.signs 32 19 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a69073402130425392439043a07274327032a0b1a24194a0ba403240a174b0834253a243a372a072b342a04274328032537182714051b241a2419431432150217120 box23973_7_gram3_run0_eq (box23973_7_gram3_run32_eq)

def box23973_7_gram3 : Tree 12 := .close 51 0x71b66172b7817690712076a997a571a49753904395626152953275327432432165a094a0a69073402130425392439043a07274327032a0b1a24194a0ba403240a174b0834253a243a372a072b342a04274328032537182714051b241a2419431432150217120
private theorem box23973_7_gram3_checked : box23973_7_gram3.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box23973_7_gram3_run (by decide +kernel)

def box23973_7_gram1 : Tree 12 := .split 54 0xa243a375a17571a4b35475327432b5717340753274327032b781405143215021324021404051432150212140213071a4ba74425332407432b78140514321502121402130a17571a4a6934253a1436352654232407120a3756342753274327032405143215021214021307320 1 2 (77756585380853) box23973_7_gram2 box23973_7_gram3
private theorem box23973_7_gram1_checked : box23973_7_gram1.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box23973_7_gram1_run box23973_7_gram1_left_eq box23973_7_gram1_right_eq box23973_7_gram2_checked box23973_7_gram3_checked

private theorem box23973_7_gram4_run : box23973_7_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_7_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_7_gram0_right

private def box23973_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram0_right 0 0 1 2 (77756585380853) false).map Grid.toRows)
private def box23973_7_gram4_left : Option (Grid 12) := box23973_7_gram4_leftRows.map Grid.ofRows
private theorem box23973_7_gram4_left_eq : splitChild? row23973Orientation.signs box23973_7_gram0_right 0 0 1 2 (77756585380853) false = box23973_7_gram4_left := by decide +kernel

private def box23973_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram0_right 0 0 1 2 (77756585380853) true).map Grid.toRows)
private def box23973_7_gram4_right : Option (Grid 12) := box23973_7_gram4_rightRows.map Grid.ofRows
private theorem box23973_7_gram4_right_eq : splitChild? row23973Orientation.signs box23973_7_gram0_right 0 0 1 2 (77756585380853) true = box23973_7_gram4_right := by decide +kernel

private def box23973_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram4_left.bind (run row23973Orientation.signs 32 0x64b0b083a243b342b2618430a395b3546193b2834253956263526542b3426342953280328271923153214321324021407120b354a35492439143b542405143215021b2402140425340515321432150216120))).map Grid.toRows)
private def box23973_7_gram5_run0 : Option (Grid 12) := box23973_7_gram5_run0Rows.map Grid.ofRows
private theorem box23973_7_gram5_run0_eq : (box23973_7_gram4_left.bind (run row23973Orientation.signs 32 0x64b0b083a243b342b2618430a395b3546193b2834253956263526542b3426342953280328271923153214321324021407120b354a35492439143b542405143215021b2402140425340515321432150216120)) = box23973_7_gram5_run0 := by decide +kernel

private def box23973_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram5_run0.bind (run row23973Orientation.signs 9 0x64b0b083a243b342b2618430a395b3546193))).map Grid.toRows)
private def box23973_7_gram5_run32 : Option (Grid 12) := box23973_7_gram5_run32Rows.map Grid.ofRows
private theorem box23973_7_gram5_run32_eq : (box23973_7_gram5_run0.bind (run row23973Orientation.signs 9 0x64b0b083a243b342b2618430a395b3546193)) = box23973_7_gram5_run32 := by decide +kernel

private theorem box23973_7_gram5_run : box23973_7_gram4_left.bind (run row23973Orientation.signs 41 0x64b0b083a243b342b2618430a395b3546193b2834253956263526542b3426342953280328271923153214321324021407120b354a35492439143b542405143215021b2402140425340515321432150216120) = box23973_7_gram5_run32 :=
  run_from_eq row23973Orientation.signs 32 9 0x64b0b083a243b342b2618430a395b3546193b2834253956263526542b3426342953280328271923153214321324021407120b354a35492439143b542405143215021b2402140425340515321432150216120 box23973_7_gram5_run0_eq (box23973_7_gram5_run32_eq)

private def box23973_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram5_run32 0 0 0 7 (181514506796357) false).map Grid.toRows)
private def box23973_7_gram5_left : Option (Grid 12) := box23973_7_gram5_leftRows.map Grid.ofRows
private theorem box23973_7_gram5_left_eq : splitChild? row23973Orientation.signs box23973_7_gram5_run32 0 0 0 7 (181514506796357) false = box23973_7_gram5_left := by decide +kernel

private def box23973_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram5_run32 0 0 0 7 (181514506796357) true).map Grid.toRows)
private def box23973_7_gram5_right : Option (Grid 12) := box23973_7_gram5_rightRows.map Grid.ofRows
private theorem box23973_7_gram5_right_eq : splitChild? row23973Orientation.signs box23973_7_gram5_run32 0 0 0 7 (181514506796357) true = box23973_7_gram5_right := by decide +kernel

private def box23973_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram5_left.bind (run row23973Orientation.signs 32 0xa287a8b482b4b26464936342843282b194a0ba90b960b940b296b06464939243a0439043a0726342a241b9a094a064a0a690ba40a340a243a043a372a172a07273207120))).map Grid.toRows)
private def box23973_7_gram6_run0 : Option (Grid 12) := box23973_7_gram6_run0Rows.map Grid.ofRows
private theorem box23973_7_gram6_run0_eq : (box23973_7_gram5_left.bind (run row23973Orientation.signs 32 0xa287a8b482b4b26464936342843282b194a0ba90b960b940b296b06464939243a0439043a0726342a241b9a094a064a0a690ba40a340a243a043a372a172a07273207120)) = box23973_7_gram6_run0 := by decide +kernel

private def box23973_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram6_run0.bind (run row23973Orientation.signs 2 0xa287a8b4))).map Grid.toRows)
private def box23973_7_gram6_run32 : Option (Grid 12) := box23973_7_gram6_run32Rows.map Grid.ofRows
private theorem box23973_7_gram6_run32_eq : (box23973_7_gram6_run0.bind (run row23973Orientation.signs 2 0xa287a8b4)) = box23973_7_gram6_run32 := by decide +kernel

private theorem box23973_7_gram6_run : box23973_7_gram5_left.bind (run row23973Orientation.signs 34 0xa287a8b482b4b26464936342843282b194a0ba90b960b940b296b06464939243a0439043a0726342a241b9a094a064a0a690ba40a340a243a043a372a172a07273207120) = box23973_7_gram6_run32 :=
  run_from_eq row23973Orientation.signs 32 2 0xa287a8b482b4b26464936342843282b194a0ba90b960b940b296b06464939243a0439043a0726342a241b9a094a064a0a690ba40a340a243a043a372a172a07273207120 box23973_7_gram6_run0_eq (box23973_7_gram6_run32_eq)

def box23973_7_gram6 : Tree 12 := .close 34 0xa287a8b482b4b26464936342843282b194a0ba90b960b940b296b06464939243a0439043a0726342a241b9a094a064a0a690ba40a340a243a043a372a172a07273207120
private theorem box23973_7_gram6_checked : box23973_7_gram6.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box23973_7_gram6_run (by decide +kernel)

private def box23973_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram5_right.bind (run row23973Orientation.signs 32 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960a0b77385ba7585b4ba74b04260427532843281327132b7818271b72164b0738585b482b4b154b283b083a072b542b342843281328032b2818271742073207120))).map Grid.toRows)
private def box23973_7_gram7_run0 : Option (Grid 12) := box23973_7_gram7_run0Rows.map Grid.ofRows
private theorem box23973_7_gram7_run0_eq : (box23973_7_gram5_right.bind (run row23973Orientation.signs 32 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960a0b77385ba7585b4ba74b04260427532843281327132b7818271b72164b0738585b482b4b154b283b083a072b542b342843281328032b2818271742073207120)) = box23973_7_gram7_run0 := by decide +kernel

private def box23973_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram7_run0.bind (run row23973Orientation.signs 21 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960))).map Grid.toRows)
private def box23973_7_gram7_run32 : Option (Grid 12) := box23973_7_gram7_run32Rows.map Grid.ofRows
private theorem box23973_7_gram7_run32_eq : (box23973_7_gram7_run0.bind (run row23973Orientation.signs 21 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960)) = box23973_7_gram7_run32 := by decide +kernel

private theorem box23973_7_gram7_run : box23973_7_gram5_right.bind (run row23973Orientation.signs 53 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960a0b77385ba7585b4ba74b04260427532843281327132b7818271b72164b0738585b482b4b154b283b083a072b542b342843281328032b2818271742073207120) = box23973_7_gram7_run32 :=
  run_from_eq row23973Orientation.signs 32 21 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960a0b77385ba7585b4ba74b04260427532843281327132b7818271b72164b0738585b482b4b154b283b083a072b542b342843281328032b2818271742073207120 box23973_7_gram7_run0_eq (box23973_7_gram7_run32_eq)

def box23973_7_gram7 : Tree 12 := .close 53 0x92b792b6b296b975b7a497a4b2839543924397629462b3427532743276b1b781827164b094a0ba90b960a0b77385ba7585b4ba74b04260427532843281327132b7818271b72164b0738585b482b4b154b283b083a072b542b342843281328032b2818271742073207120
private theorem box23973_7_gram7_checked : box23973_7_gram7.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box23973_7_gram7_run (by decide +kernel)

def box23973_7_gram5 : Tree 12 := .split 41 0x64b0b083a243b342b2618430a395b3546193b2834253956263526542b3426342953280328271923153214321324021407120b354a35492439143b542405143215021b2402140425340515321432150216120 0 7 (181514506796357) box23973_7_gram6 box23973_7_gram7
private theorem box23973_7_gram5_checked : box23973_7_gram5.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box23973_7_gram5_run box23973_7_gram5_left_eq box23973_7_gram5_right_eq box23973_7_gram6_checked box23973_7_gram7_checked

private def box23973_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram4_right.bind (run row23973Orientation.signs 17 0x2130a243635274323240615265424051432150212130425332404051432150212130))).map Grid.toRows)
private def box23973_7_gram8_run0 : Option (Grid 12) := box23973_7_gram8_run0Rows.map Grid.ofRows
private theorem box23973_7_gram8_run0_eq : (box23973_7_gram4_right.bind (run row23973Orientation.signs 17 0x2130a243635274323240615265424051432150212130425332404051432150212130)) = box23973_7_gram8_run0 := by decide +kernel

private theorem box23973_7_gram8_run : box23973_7_gram4_right.bind (run row23973Orientation.signs 17 0x2130a243635274323240615265424051432150212130425332404051432150212130) = box23973_7_gram8_run0 :=
  box23973_7_gram8_run0_eq

private def box23973_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram8_run0 0 0 0 7 (181514506796357) false).map Grid.toRows)
private def box23973_7_gram8_left : Option (Grid 12) := box23973_7_gram8_leftRows.map Grid.ofRows
private theorem box23973_7_gram8_left_eq : splitChild? row23973Orientation.signs box23973_7_gram8_run0 0 0 0 7 (181514506796357) false = box23973_7_gram8_left := by decide +kernel

private def box23973_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram8_run0 0 0 0 7 (181514506796357) true).map Grid.toRows)
private def box23973_7_gram8_right : Option (Grid 12) := box23973_7_gram8_rightRows.map Grid.ofRows
private theorem box23973_7_gram8_right_eq : splitChild? row23973Orientation.signs box23973_7_gram8_run0 0 0 0 7 (181514506796357) true = box23973_7_gram8_right := by decide +kernel

private def box23973_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram8_left.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a3959543924390439562654294a09243a07294a0b354a243a372a072b571b241a241a375a175a1b4ba74425375328032b78182719431732153214321742073207120))).map Grid.toRows)
private def box23973_7_gram9_run0 : Option (Grid 12) := box23973_7_gram9_run0Rows.map Grid.ofRows
private theorem box23973_7_gram9_run0_eq : (box23973_7_gram8_left.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a3959543924390439562654294a09243a07294a0b354a243a372a072b571b241a241a375a175a1b4ba74425375328032b78182719431732153214321742073207120)) = box23973_7_gram9_run0 := by decide +kernel

private def box23973_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_run0.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a395))).map Grid.toRows)
private def box23973_7_gram9_run32 : Option (Grid 12) := box23973_7_gram9_run32Rows.map Grid.ofRows
private theorem box23973_7_gram9_run32_eq : (box23973_7_gram9_run0.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a395)) = box23973_7_gram9_run32 := by decide +kernel

private def box23973_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_run32.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692))).map Grid.toRows)
private def box23973_7_gram9_run64 : Option (Grid 12) := box23973_7_gram9_run64Rows.map Grid.ofRows
private theorem box23973_7_gram9_run64_eq : (box23973_7_gram9_run32.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692)) = box23973_7_gram9_run64 := by decide +kernel

private def box23973_7_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_run64.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395))).map Grid.toRows)
private def box23973_7_gram9_run96 : Option (Grid 12) := box23973_7_gram9_run96Rows.map Grid.ofRows
private theorem box23973_7_gram9_run96_eq : (box23973_7_gram9_run64.bind (run row23973Orientation.signs 32 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395)) = box23973_7_gram9_run96 := by decide +kernel

private def box23973_7_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_run96.bind (run row23973Orientation.signs 9 0x73b8a07697a5a675904395626542b3426142))).map Grid.toRows)
private def box23973_7_gram9_run128 : Option (Grid 12) := box23973_7_gram9_run128Rows.map Grid.ofRows
private theorem box23973_7_gram9_run128_eq : (box23973_7_gram9_run96.bind (run row23973Orientation.signs 9 0x73b8a07697a5a675904395626542b3426142)) = box23973_7_gram9_run128 := by decide +kernel

private theorem box23973_7_gram9_run : box23973_7_gram8_left.bind (run row23973Orientation.signs 137 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a3959543924390439562654294a09243a07294a0b354a243a372a072b571b241a241a375a175a1b4ba74425375328032b78182719431732153214321742073207120) = box23973_7_gram9_run128 :=
  run_from_eq row23973Orientation.signs 32 105 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a3959543924390439562654294a09243a07294a0b354a243a372a072b571b241a241a375a175a1b4ba74425375328032b78182719431732153214321742073207120 box23973_7_gram9_run0_eq (run_from_eq row23973Orientation.signs 32 73 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a395 box23973_7_gram9_run32_eq (run_from_eq row23973Orientation.signs 32 41 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692 box23973_7_gram9_run64_eq (run_from_eq row23973Orientation.signs 32 9 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395 box23973_7_gram9_run96_eq (box23973_7_gram9_run128_eq))))

private def box23973_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram9_run128 0 0 0 7 (168900074997547) false).map Grid.toRows)
private def box23973_7_gram9_left : Option (Grid 12) := box23973_7_gram9_leftRows.map Grid.ofRows
private theorem box23973_7_gram9_left_eq : splitChild? row23973Orientation.signs box23973_7_gram9_run128 0 0 0 7 (168900074997547) false = box23973_7_gram9_left := by decide +kernel

private def box23973_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram9_run128 0 0 0 7 (168900074997547) true).map Grid.toRows)
private def box23973_7_gram9_right : Option (Grid 12) := box23973_7_gram9_rightRows.map Grid.ofRows
private theorem box23973_7_gram9_right_eq : splitChild? row23973Orientation.signs box23973_7_gram9_run128 0 0 0 7 (168900074997547) true = box23973_7_gram9_right := by decide +kernel

private def box23973_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_left.bind (run row23973Orientation.signs 14 0xb960b940b097b97697a59043b042753276b1b76194a07690b9609760))).map Grid.toRows)
private def box23973_7_gram10_run0 : Option (Grid 12) := box23973_7_gram10_run0Rows.map Grid.ofRows
private theorem box23973_7_gram10_run0_eq : (box23973_7_gram9_left.bind (run row23973Orientation.signs 14 0xb960b940b097b97697a59043b042753276b1b76194a07690b9609760)) = box23973_7_gram10_run0 := by decide +kernel

private theorem box23973_7_gram10_run : box23973_7_gram9_left.bind (run row23973Orientation.signs 14 0xb960b940b097b97697a59043b042753276b1b76194a07690b9609760) = box23973_7_gram10_run0 :=
  box23973_7_gram10_run0_eq

def box23973_7_gram10 : Tree 12 := .close 14 0xb960b940b097b97697a59043b042753276b1b76194a07690b9609760
private theorem box23973_7_gram10_checked : box23973_7_gram10.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box23973_7_gram10_run (by decide +kernel)

private def box23973_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram9_right.bind (run row23973Orientation.signs 20 0x40b6b07676a56493b0839453607263426042753276b1b7815371b76194a064a0a690769073207120))).map Grid.toRows)
private def box23973_7_gram11_run0 : Option (Grid 12) := box23973_7_gram11_run0Rows.map Grid.ofRows
private theorem box23973_7_gram11_run0_eq : (box23973_7_gram9_right.bind (run row23973Orientation.signs 20 0x40b6b07676a56493b0839453607263426042753276b1b7815371b76194a064a0a690769073207120)) = box23973_7_gram11_run0 := by decide +kernel

private theorem box23973_7_gram11_run : box23973_7_gram9_right.bind (run row23973Orientation.signs 20 0x40b6b07676a56493b0839453607263426042753276b1b7815371b76194a064a0a690769073207120) = box23973_7_gram11_run0 :=
  box23973_7_gram11_run0_eq

def box23973_7_gram11 : Tree 12 := .close 20 0x40b6b07676a56493b0839453607263426042753276b1b7815371b76194a064a0a690769073207120
private theorem box23973_7_gram11_checked : box23973_7_gram11.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box23973_7_gram11_run (by decide +kernel)

def box23973_7_gram9 : Tree 12 := .split 137 0x73b8a07697a5a675904395626542b34261426042753276b1b76194a0a6907690649073b8b2a7b296a07697a5ba74a2439243a043904395626142604276b1b76194a0a69076906490b940a340a07697a5a395b0839453924390439562b3426142604276b1b76194a0a69076906490976097a59453924390437692a0729562614294a06490976097a59453a243924390437692a072956294a09760a34097a5a395a243924390437692a072956294a0a34097a5a3959753a24392439043a072956294a0a395a2439243a0439043956294a0a3959543924390439562654294a09243a07294a0b354a243a372a072b571b241a241a375a175a1b4ba74425375328032b78182719431732153214321742073207120 0 7 (168900074997547) box23973_7_gram10 box23973_7_gram11
private theorem box23973_7_gram9_checked : box23973_7_gram9.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box23973_7_gram9_run box23973_7_gram9_left_eq box23973_7_gram9_right_eq box23973_7_gram10_checked box23973_7_gram11_checked

private def box23973_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120))).map Grid.toRows)
private def box23973_7_gram12_run0 : Option (Grid 12) := box23973_7_gram12_run0Rows.map Grid.ofRows
private theorem box23973_7_gram12_run0_eq : (box23973_7_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120)) = box23973_7_gram12_run0 := by decide +kernel

private theorem box23973_7_gram12_run : box23973_7_gram8_right.bind (run row23973Orientation.signs 2 0xb7817120) = box23973_7_gram12_run0 :=
  box23973_7_gram12_run0_eq

private def box23973_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram12_run0 0 0 0 7 (194128938595166) false).map Grid.toRows)
private def box23973_7_gram12_left : Option (Grid 12) := box23973_7_gram12_leftRows.map Grid.ofRows
private theorem box23973_7_gram12_left_eq : splitChild? row23973Orientation.signs box23973_7_gram12_run0 0 0 0 7 (194128938595166) false = box23973_7_gram12_left := by decide +kernel

private def box23973_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram12_run0 0 0 0 7 (194128938595166) true).map Grid.toRows)
private def box23973_7_gram12_right : Option (Grid 12) := box23973_7_gram12_rightRows.map Grid.ofRows
private theorem box23973_7_gram12_right_eq : splitChild? row23973Orientation.signs box23973_7_gram12_run0 0 0 0 7 (194128938595166) true = box23973_7_gram12_right := by decide +kernel

private def box23973_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram12_left.bind (run row23973Orientation.signs 5 0xa1b7ba74b154b5717420))).map Grid.toRows)
private def box23973_7_gram13_run0 : Option (Grid 12) := box23973_7_gram13_run0Rows.map Grid.ofRows
private theorem box23973_7_gram13_run0_eq : (box23973_7_gram12_left.bind (run row23973Orientation.signs 5 0xa1b7ba74b154b5717420)) = box23973_7_gram13_run0 := by decide +kernel

private theorem box23973_7_gram13_run : box23973_7_gram12_left.bind (run row23973Orientation.signs 5 0xa1b7ba74b154b5717420) = box23973_7_gram13_run0 :=
  box23973_7_gram13_run0_eq

private def box23973_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram13_run0 0 0 1 2 (90214396572547) false).map Grid.toRows)
private def box23973_7_gram13_left : Option (Grid 12) := box23973_7_gram13_leftRows.map Grid.ofRows
private theorem box23973_7_gram13_left_eq : splitChild? row23973Orientation.signs box23973_7_gram13_run0 0 0 1 2 (90214396572547) false = box23973_7_gram13_left := by decide +kernel

private def box23973_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram13_run0 0 0 1 2 (90214396572547) true).map Grid.toRows)
private def box23973_7_gram13_right : Option (Grid 12) := box23973_7_gram13_rightRows.map Grid.ofRows
private theorem box23973_7_gram13_right_eq : splitChild? row23973Orientation.signs box23973_7_gram13_run0 0 0 1 2 (90214396572547) true = box23973_7_gram13_right := by decide +kernel

private def box23973_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram13_left.bind (run row23973Orientation.signs 32 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271b04164b094a032407420a0b7738585b4ba74b3544253a0726052b142b0427532843274328132b781b271827142514051b241a241732153214321502171203210))).map Grid.toRows)
private def box23973_7_gram14_run0 : Option (Grid 12) := box23973_7_gram14_run0Rows.map Grid.ofRows
private theorem box23973_7_gram14_run0_eq : (box23973_7_gram13_left.bind (run row23973Orientation.signs 32 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271b04164b094a032407420a0b7738585b4ba74b3544253a0726052b142b0427532843274328132b781b271827142514051b241a241732153214321502171203210)) = box23973_7_gram14_run0 := by decide +kernel

private def box23973_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram14_run0.bind (run row23973Orientation.signs 21 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271))).map Grid.toRows)
private def box23973_7_gram14_run32 : Option (Grid 12) := box23973_7_gram14_run32Rows.map Grid.ofRows
private theorem box23973_7_gram14_run32_eq : (box23973_7_gram14_run0.bind (run row23973Orientation.signs 21 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271)) = box23973_7_gram14_run32 := by decide +kernel

private theorem box23973_7_gram14_run : box23973_7_gram13_left.bind (run row23973Orientation.signs 53 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271b04164b094a032407420a0b7738585b4ba74b3544253a0726052b142b0427532843274328132b781b271827142514051b241a241732153214321502171203210) = box23973_7_gram14_run32 :=
  run_from_eq row23973Orientation.signs 32 21 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271b04164b094a032407420a0b7738585b4ba74b3544253a0726052b142b0427532843274328132b781b271827142514051b241a241732153214321502171203210 box23973_7_gram14_run0_eq (box23973_7_gram14_run32_eq)

def box23973_7_gram14 : Tree 12 := .close 53 0xb2646493b283b3426342827164b094a064a0a690a0b7ba75ba749043b042604275328132b781b2718271b04164b094a032407420a0b7738585b4ba74b3544253a0726052b142b0427532843274328132b781b271827142514051b241a241732153214321502171203210
private theorem box23973_7_gram14_checked : box23973_7_gram14.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box23973_7_gram14_run (by decide +kernel)

private def box23973_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram13_right.bind (run row23973Orientation.signs 32 0x649364b26342b271b241432164b094a064a0a6907120a0b7b7a5ba75ba74b0546052b142b04275327432b781b27142514051b241732153215021213071203210))).map Grid.toRows)
private def box23973_7_gram15_run0 : Option (Grid 12) := box23973_7_gram15_run0Rows.map Grid.ofRows
private theorem box23973_7_gram15_run0_eq : (box23973_7_gram13_right.bind (run row23973Orientation.signs 32 0x649364b26342b271b241432164b094a064a0a6907120a0b7b7a5ba75ba74b0546052b142b04275327432b781b27142514051b241732153215021213071203210)) = box23973_7_gram15_run0 := by decide +kernel

private theorem box23973_7_gram15_run : box23973_7_gram13_right.bind (run row23973Orientation.signs 32 0x649364b26342b271b241432164b094a064a0a6907120a0b7b7a5ba75ba74b0546052b142b04275327432b781b27142514051b241732153215021213071203210) = box23973_7_gram15_run0 :=
  box23973_7_gram15_run0_eq

def box23973_7_gram15 : Tree 12 := .close 32 0x649364b26342b271b241432164b094a064a0a6907120a0b7b7a5ba75ba74b0546052b142b04275327432b781b27142514051b241732153215021213071203210
private theorem box23973_7_gram15_checked : box23973_7_gram15.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box23973_7_gram15_run (by decide +kernel)

def box23973_7_gram13 : Tree 12 := .split 5 0xa1b7ba74b154b5717420 1 2 (90214396572547) box23973_7_gram14 box23973_7_gram15
private theorem box23973_7_gram13_checked : box23973_7_gram13.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box23973_7_gram13_run box23973_7_gram13_left_eq box23973_7_gram13_right_eq box23973_7_gram14_checked box23973_7_gram15_checked

private def box23973_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram12_right.bind (run row23973Orientation.signs 9 0x738585b4b1548432b781b571827173207120))).map Grid.toRows)
private def box23973_7_gram16_run0 : Option (Grid 12) := box23973_7_gram16_run0Rows.map Grid.ofRows
private theorem box23973_7_gram16_run0_eq : (box23973_7_gram12_right.bind (run row23973Orientation.signs 9 0x738585b4b1548432b781b571827173207120)) = box23973_7_gram16_run0 := by decide +kernel

private theorem box23973_7_gram16_run : box23973_7_gram12_right.bind (run row23973Orientation.signs 9 0x738585b4b1548432b781b571827173207120) = box23973_7_gram16_run0 :=
  box23973_7_gram16_run0_eq

private def box23973_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram16_run0 0 0 1 2 (90214396572547) false).map Grid.toRows)
private def box23973_7_gram16_left : Option (Grid 12) := box23973_7_gram16_leftRows.map Grid.ofRows
private theorem box23973_7_gram16_left_eq : splitChild? row23973Orientation.signs box23973_7_gram16_run0 0 0 1 2 (90214396572547) false = box23973_7_gram16_left := by decide +kernel

private def box23973_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_7_gram16_run0 0 0 1 2 (90214396572547) true).map Grid.toRows)
private def box23973_7_gram16_right : Option (Grid 12) := box23973_7_gram16_rightRows.map Grid.ofRows
private theorem box23973_7_gram16_right_eq : splitChild? row23973Orientation.signs box23973_7_gram16_run0 0 0 1 2 (90214396572547) true = box23973_7_gram16_right := by decide +kernel

private def box23973_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram16_left.bind (run row23973Orientation.signs 32 0xb296b97597a4b283954392439762956294626542b3427532743276b1b7818271923164b091b094a0b960a0b77385ba7585b4ba74b354924360526142b0427532843274328132b781b571b27182714251405153214321502171203210))).map Grid.toRows)
private def box23973_7_gram17_run0 : Option (Grid 12) := box23973_7_gram17_run0Rows.map Grid.ofRows
private theorem box23973_7_gram17_run0_eq : (box23973_7_gram16_left.bind (run row23973Orientation.signs 32 0xb296b97597a4b283954392439762956294626542b3427532743276b1b7818271923164b091b094a0b960a0b77385ba7585b4ba74b354924360526142b0427532843274328132b781b571b27182714251405153214321502171203210)) = box23973_7_gram17_run0 := by decide +kernel

private def box23973_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram17_run0.bind (run row23973Orientation.signs 14 0xb296b97597a4b283954392439762956294626542b3427532743276b1))).map Grid.toRows)
private def box23973_7_gram17_run32 : Option (Grid 12) := box23973_7_gram17_run32Rows.map Grid.ofRows
private theorem box23973_7_gram17_run32_eq : (box23973_7_gram17_run0.bind (run row23973Orientation.signs 14 0xb296b97597a4b283954392439762956294626542b3427532743276b1)) = box23973_7_gram17_run32 := by decide +kernel

private theorem box23973_7_gram17_run : box23973_7_gram16_left.bind (run row23973Orientation.signs 46 0xb296b97597a4b283954392439762956294626542b3427532743276b1b7818271923164b091b094a0b960a0b77385ba7585b4ba74b354924360526142b0427532843274328132b781b571b27182714251405153214321502171203210) = box23973_7_gram17_run32 :=
  run_from_eq row23973Orientation.signs 32 14 0xb296b97597a4b283954392439762956294626542b3427532743276b1b7818271923164b091b094a0b960a0b77385ba7585b4ba74b354924360526142b0427532843274328132b781b571b27182714251405153214321502171203210 box23973_7_gram17_run0_eq (box23973_7_gram17_run32_eq)

def box23973_7_gram17 : Tree 12 := .close 46 0xb296b97597a4b283954392439762956294626542b3427532743276b1b7818271923164b091b094a0b960a0b77385ba7585b4ba74b354924360526142b0427532843274328132b781b571b27182714251405153214321502171203210
private theorem box23973_7_gram17_checked : box23973_7_gram17.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box23973_7_gram17_run (by decide +kernel)

private def box23973_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_7_gram16_right.bind (run row23973Orientation.signs 27 0x649364b26342b271b241432164b094a07120a0b7ba75ba74b054b142b0427432b781b571b27142514051b24173215021213071203210))).map Grid.toRows)
private def box23973_7_gram18_run0 : Option (Grid 12) := box23973_7_gram18_run0Rows.map Grid.ofRows
private theorem box23973_7_gram18_run0_eq : (box23973_7_gram16_right.bind (run row23973Orientation.signs 27 0x649364b26342b271b241432164b094a07120a0b7ba75ba74b054b142b0427432b781b571b27142514051b24173215021213071203210)) = box23973_7_gram18_run0 := by decide +kernel

private theorem box23973_7_gram18_run : box23973_7_gram16_right.bind (run row23973Orientation.signs 27 0x649364b26342b271b241432164b094a07120a0b7ba75ba74b054b142b0427432b781b571b27142514051b24173215021213071203210) = box23973_7_gram18_run0 :=
  box23973_7_gram18_run0_eq

def box23973_7_gram18 : Tree 12 := .close 27 0x649364b26342b271b241432164b094a07120a0b7ba75ba74b054b142b0427432b781b571b27142514051b24173215021213071203210
private theorem box23973_7_gram18_checked : box23973_7_gram18.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box23973_7_gram18_run (by decide +kernel)

def box23973_7_gram16 : Tree 12 := .split 9 0x738585b4b1548432b781b571827173207120 1 2 (90214396572547) box23973_7_gram17 box23973_7_gram18
private theorem box23973_7_gram16_checked : box23973_7_gram16.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box23973_7_gram16_run box23973_7_gram16_left_eq box23973_7_gram16_right_eq box23973_7_gram17_checked box23973_7_gram18_checked

def box23973_7_gram12 : Tree 12 := .split 2 0xb7817120 0 7 (194128938595166) box23973_7_gram13 box23973_7_gram16
private theorem box23973_7_gram12_checked : box23973_7_gram12.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box23973_7_gram12_run box23973_7_gram12_left_eq box23973_7_gram12_right_eq box23973_7_gram13_checked box23973_7_gram16_checked

def box23973_7_gram8 : Tree 12 := .split 17 0x2130a243635274323240615265424051432150212130425332404051432150212130 0 7 (181514506796357) box23973_7_gram9 box23973_7_gram12
private theorem box23973_7_gram8_checked : box23973_7_gram8.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box23973_7_gram8_run box23973_7_gram8_left_eq box23973_7_gram8_right_eq box23973_7_gram9_checked box23973_7_gram12_checked

def box23973_7_gram4 : Tree 12 := .split 0 0x0 1 2 (77756585380853) box23973_7_gram5 box23973_7_gram8
private theorem box23973_7_gram4_checked : box23973_7_gram4.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_7_gram4_run box23973_7_gram4_left_eq box23973_7_gram4_right_eq box23973_7_gram5_checked box23973_7_gram8_checked

def box23973_7_gram0 : Tree 12 := .split 28 0x324042534051432150213240214021304253405143215021324021304253432132404253213032104321213032104251b041214021303210 0 7 (156285643198738) box23973_7_gram1 box23973_7_gram4
private theorem box23973_7_gram0_checked : box23973_7_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_7_start = true :=
  Tree.checkToFrom_split_eq box23973_7_gram0_run box23973_7_gram0_left_eq box23973_7_gram0_right_eq box23973_7_gram1_checked box23973_7_gram4_checked

def box23973_7 : CoherenceTree 12 := .box box23973_7_gram0

theorem box23973_7_checked : box23973_7.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23973_7_gram0)
    box23973_7_start_eq box23973_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
