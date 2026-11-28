module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27519_5_start : Option (Grid 12) := box27519_5_startRows.map Grid.ofRows
private theorem box27519_5_start_eq : (some (angleStart row27519Pattern row27519Cuts (205635062673177, 206004498580110))) = box27519_5_start := by decide +kernel

private def box27519_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_start.bind (run row27519Orientation.signs 12 0xa784a1847184917484a1a184718484a1a18484a1a18484a7))).map Grid.toRows)
private def box27519_5_gram0_run0 : Option (Grid 12) := box27519_5_gram0_run0Rows.map Grid.ofRows
private theorem box27519_5_gram0_run0_eq : (box27519_5_start.bind (run row27519Orientation.signs 12 0xa784a1847184917484a1a184718484a1a18484a1a18484a7)) = box27519_5_gram0_run0 := by decide +kernel

private theorem box27519_5_gram0_run : box27519_5_start.bind (run row27519Orientation.signs 12 0xa784a1847184917484a1a184718484a1a18484a1a18484a7) = box27519_5_gram0_run0 :=
  box27519_5_gram0_run0_eq

private def box27519_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram0_run0 0 0 5 9 (-99909458965930) false).map Grid.toRows)
private def box27519_5_gram0_left : Option (Grid 12) := box27519_5_gram0_leftRows.map Grid.ofRows
private theorem box27519_5_gram0_left_eq : splitChild? row27519Orientation.signs box27519_5_gram0_run0 0 0 5 9 (-99909458965930) false = box27519_5_gram0_left := by decide +kernel

private def box27519_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram0_run0 0 0 5 9 (-99909458965930) true).map Grid.toRows)
private def box27519_5_gram0_right : Option (Grid 12) := box27519_5_gram0_rightRows.map Grid.ofRows
private theorem box27519_5_gram0_right_eq : splitChild? row27519Orientation.signs box27519_5_gram0_run0 0 0 5 9 (-99909458965930) true = box27519_5_gram0_right := by decide +kernel

private def box27519_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram0_left.bind (run row27519Orientation.signs 4 0x6094967143959153))).map Grid.toRows)
private def box27519_5_gram1_run0 : Option (Grid 12) := box27519_5_gram1_run0Rows.map Grid.ofRows
private theorem box27519_5_gram1_run0_eq : (box27519_5_gram0_left.bind (run row27519Orientation.signs 4 0x6094967143959153)) = box27519_5_gram1_run0 := by decide +kernel

private theorem box27519_5_gram1_run : box27519_5_gram0_left.bind (run row27519Orientation.signs 4 0x6094967143959153) = box27519_5_gram1_run0 :=
  box27519_5_gram1_run0_eq

private def box27519_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram1_run0 0 0 1 9 (103182400911331) false).map Grid.toRows)
private def box27519_5_gram1_left : Option (Grid 12) := box27519_5_gram1_leftRows.map Grid.ofRows
private theorem box27519_5_gram1_left_eq : splitChild? row27519Orientation.signs box27519_5_gram1_run0 0 0 1 9 (103182400911331) false = box27519_5_gram1_left := by decide +kernel

private def box27519_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram1_run0 0 0 1 9 (103182400911331) true).map Grid.toRows)
private def box27519_5_gram1_right : Option (Grid 12) := box27519_5_gram1_rightRows.map Grid.ofRows
private theorem box27519_5_gram1_right_eq : splitChild? row27519Orientation.signs box27519_5_gram1_run0 0 0 1 9 (103182400911331) true = box27519_5_gram1_right := by decide +kernel

private def box27519_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram1_left.bind (run row27519Orientation.signs 26 0x76107194609461749764906460727062769170919671719076206094718484936072706276914391709196719831903160212160))).map Grid.toRows)
private def box27519_5_gram2_run0 : Option (Grid 12) := box27519_5_gram2_run0Rows.map Grid.ofRows
private theorem box27519_5_gram2_run0_eq : (box27519_5_gram1_left.bind (run row27519Orientation.signs 26 0x76107194609461749764906460727062769170919671719076206094718484936072706276914391709196719831903160212160)) = box27519_5_gram2_run0 := by decide +kernel

private theorem box27519_5_gram2_run : box27519_5_gram1_left.bind (run row27519Orientation.signs 26 0x76107194609461749764906460727062769170919671719076206094718484936072706276914391709196719831903160212160) = box27519_5_gram2_run0 :=
  box27519_5_gram2_run0_eq

def box27519_5_gram2 : Tree 12 := .close 26 0x76107194609461749764906460727062769170919671719076206094718484936072706276914391709196719831903160212160
private theorem box27519_5_gram2_checked : box27519_5_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_5_gram2_run (by decide +kernel)

private def box27519_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram1_right.bind (run row27519Orientation.signs 17 0x609470627691967171907062ba95b195a19560944031951076914391509196719031))).map Grid.toRows)
private def box27519_5_gram3_run0 : Option (Grid 12) := box27519_5_gram3_run0Rows.map Grid.ofRows
private theorem box27519_5_gram3_run0_eq : (box27519_5_gram1_right.bind (run row27519Orientation.signs 17 0x609470627691967171907062ba95b195a19560944031951076914391509196719031)) = box27519_5_gram3_run0 := by decide +kernel

private theorem box27519_5_gram3_run : box27519_5_gram1_right.bind (run row27519Orientation.signs 17 0x609470627691967171907062ba95b195a19560944031951076914391509196719031) = box27519_5_gram3_run0 :=
  box27519_5_gram3_run0_eq

private def box27519_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram3_run0 0 0 1 9 (125560649142377) false).map Grid.toRows)
private def box27519_5_gram3_left : Option (Grid 12) := box27519_5_gram3_leftRows.map Grid.ofRows
private theorem box27519_5_gram3_left_eq : splitChild? row27519Orientation.signs box27519_5_gram3_run0 0 0 1 9 (125560649142377) false = box27519_5_gram3_left := by decide +kernel

private def box27519_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram3_run0 0 0 1 9 (125560649142377) true).map Grid.toRows)
private def box27519_5_gram3_right : Option (Grid 12) := box27519_5_gram3_rightRows.map Grid.ofRows
private theorem box27519_5_gram3_right_eq : splitChild? row27519Orientation.signs box27519_5_gram3_run0 0 0 1 9 (125560649142377) true = box27519_5_gram3_right := by decide +kernel

private def box27519_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram3_left.bind (run row27519Orientation.signs 32 0x86a5a68565848564865465b386726372a6b186a17691a6718271a76186418541734154317190762061203210a6b96394609460727062769154914391709196719031602171902160))).map Grid.toRows)
private def box27519_5_gram4_run0 : Option (Grid 12) := box27519_5_gram4_run0Rows.map Grid.ofRows
private theorem box27519_5_gram4_run0_eq : (box27519_5_gram3_left.bind (run row27519Orientation.signs 32 0x86a5a68565848564865465b386726372a6b186a17691a6718271a76186418541734154317190762061203210a6b96394609460727062769154914391709196719031602171902160)) = box27519_5_gram4_run0 := by decide +kernel

private def box27519_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram4_run0.bind (run row27519Orientation.signs 4 0x86a5a68565848564))).map Grid.toRows)
private def box27519_5_gram4_run32 : Option (Grid 12) := box27519_5_gram4_run32Rows.map Grid.ofRows
private theorem box27519_5_gram4_run32_eq : (box27519_5_gram4_run0.bind (run row27519Orientation.signs 4 0x86a5a68565848564)) = box27519_5_gram4_run32 := by decide +kernel

private theorem box27519_5_gram4_run : box27519_5_gram3_left.bind (run row27519Orientation.signs 36 0x86a5a68565848564865465b386726372a6b186a17691a6718271a76186418541734154317190762061203210a6b96394609460727062769154914391709196719031602171902160) = box27519_5_gram4_run32 :=
  run_from_eq row27519Orientation.signs 32 4 0x86a5a68565848564865465b386726372a6b186a17691a6718271a76186418541734154317190762061203210a6b96394609460727062769154914391709196719031602171902160 box27519_5_gram4_run0_eq (box27519_5_gram4_run32_eq)

def box27519_5_gram4 : Tree 12 := .close 36 0x86a5a68565848564865465b386726372a6b186a17691a6718271a76186418541734154317190762061203210a6b96394609460727062769154914391709196719031602171902160
private theorem box27519_5_gram4_checked : box27519_5_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_5_gram4_run (by decide +kernel)

private def box27519_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram3_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_5_gram5_run0 : Option (Grid 12) := box27519_5_gram5_run0Rows.map Grid.ofRows
private theorem box27519_5_gram5_run0_eq : (box27519_5_gram3_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_5_gram5_run0 := by decide +kernel

private theorem box27519_5_gram5_run : box27519_5_gram3_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_5_gram5_run0 :=
  box27519_5_gram5_run0_eq

def box27519_5_gram5 : Tree 12 := .close 1 0x9051
private theorem box27519_5_gram5_checked : box27519_5_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27519_5_gram5_run (by decide +kernel)

def box27519_5_gram3 : Tree 12 := .split 17 0x609470627691967171907062ba95b195a19560944031951076914391509196719031 1 9 (125560649142377) box27519_5_gram4 box27519_5_gram5
private theorem box27519_5_gram3_checked : box27519_5_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_5_gram3_run box27519_5_gram3_left_eq box27519_5_gram3_right_eq box27519_5_gram4_checked box27519_5_gram5_checked

def box27519_5_gram1 : Tree 12 := .split 4 0x6094967143959153 1 9 (103182400911331) box27519_5_gram2 box27519_5_gram3
private theorem box27519_5_gram1_checked : box27519_5_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_5_gram1_run box27519_5_gram1_left_eq box27519_5_gram1_right_eq box27519_5_gram2_checked box27519_5_gram3_checked

private def box27519_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram0_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_5_gram6_run0 : Option (Grid 12) := box27519_5_gram6_run0Rows.map Grid.ofRows
private theorem box27519_5_gram6_run0_eq : (box27519_5_gram0_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_5_gram6_run0 := by decide +kernel

private theorem box27519_5_gram6_run : box27519_5_gram0_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_5_gram6_run0 :=
  box27519_5_gram6_run0_eq

private def box27519_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram6_run0 0 0 1 9 (132215201514674) false).map Grid.toRows)
private def box27519_5_gram6_left : Option (Grid 12) := box27519_5_gram6_leftRows.map Grid.ofRows
private theorem box27519_5_gram6_left_eq : splitChild? row27519Orientation.signs box27519_5_gram6_run0 0 0 1 9 (132215201514674) false = box27519_5_gram6_left := by decide +kernel

private def box27519_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram6_run0 0 0 1 9 (132215201514674) true).map Grid.toRows)
private def box27519_5_gram6_right : Option (Grid 12) := box27519_5_gram6_rightRows.map Grid.ofRows
private theorem box27519_5_gram6_right_eq : splitChild? row27519Orientation.signs box27519_5_gram6_run0 0 0 1 9 (132215201514674) true = box27519_5_gram6_right := by decide +kernel

private def box27519_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram6_left.bind (run row27519Orientation.signs 6 0x706276916094967171949841))).map Grid.toRows)
private def box27519_5_gram7_run0 : Option (Grid 12) := box27519_5_gram7_run0Rows.map Grid.ofRows
private theorem box27519_5_gram7_run0_eq : (box27519_5_gram6_left.bind (run row27519Orientation.signs 6 0x706276916094967171949841)) = box27519_5_gram7_run0 := by decide +kernel

private theorem box27519_5_gram7_run : box27519_5_gram6_left.bind (run row27519Orientation.signs 6 0x706276916094967171949841) = box27519_5_gram7_run0 :=
  box27519_5_gram7_run0_eq

private def box27519_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram7_run0 0 0 5 9 (-59446506601808) false).map Grid.toRows)
private def box27519_5_gram7_left : Option (Grid 12) := box27519_5_gram7_leftRows.map Grid.ofRows
private theorem box27519_5_gram7_left_eq : splitChild? row27519Orientation.signs box27519_5_gram7_run0 0 0 5 9 (-59446506601808) false = box27519_5_gram7_left := by decide +kernel

private def box27519_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram7_run0 0 0 5 9 (-59446506601808) true).map Grid.toRows)
private def box27519_5_gram7_right : Option (Grid 12) := box27519_5_gram7_rightRows.map Grid.ofRows
private theorem box27519_5_gram7_right_eq : splitChild? row27519Orientation.signs box27519_5_gram7_run0 0 0 5 9 (-59446506601808) true = box27519_5_gram7_right := by decide +kernel

private def box27519_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram7_left.bind (run row27519Orientation.signs 32 0x32102130321060212130321032702130321070627691213032106094967171903270213032107062769160949671719032702130321070626094769196717190327021303210))).map Grid.toRows)
private def box27519_5_gram8_run0 : Option (Grid 12) := box27519_5_gram8_run0Rows.map Grid.ofRows
private theorem box27519_5_gram8_run0_eq : (box27519_5_gram7_left.bind (run row27519Orientation.signs 32 0x32102130321060212130321032702130321070627691213032106094967171903270213032107062769160949671719032702130321070626094769196717190327021303210)) = box27519_5_gram8_run0 := by decide +kernel

private def box27519_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram8_run0.bind (run row27519Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box27519_5_gram8_run32 : Option (Grid 12) := box27519_5_gram8_run32Rows.map Grid.ofRows
private theorem box27519_5_gram8_run32_eq : (box27519_5_gram8_run0.bind (run row27519Orientation.signs 3 0x321021303210)) = box27519_5_gram8_run32 := by decide +kernel

private theorem box27519_5_gram8_run : box27519_5_gram7_left.bind (run row27519Orientation.signs 35 0x32102130321060212130321032702130321070627691213032106094967171903270213032107062769160949671719032702130321070626094769196717190327021303210) = box27519_5_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 3 0x32102130321060212130321032702130321070627691213032106094967171903270213032107062769160949671719032702130321070626094769196717190327021303210 box27519_5_gram8_run0_eq (box27519_5_gram8_run32_eq)

private def box27519_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram8_run32 0 0 1 9 (95320552981956) false).map Grid.toRows)
private def box27519_5_gram8_left : Option (Grid 12) := box27519_5_gram8_leftRows.map Grid.ofRows
private theorem box27519_5_gram8_left_eq : splitChild? row27519Orientation.signs box27519_5_gram8_run32 0 0 1 9 (95320552981956) false = box27519_5_gram8_left := by decide +kernel

private def box27519_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram8_run32 0 0 1 9 (95320552981956) true).map Grid.toRows)
private def box27519_5_gram8_right : Option (Grid 12) := box27519_5_gram8_rightRows.map Grid.ofRows
private theorem box27519_5_gram8_right_eq : splitChild? row27519Orientation.signs box27519_5_gram8_run32 0 0 1 9 (95320552981956) true = box27519_5_gram8_right := by decide +kernel

private def box27519_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram8_left.bind (run row27519Orientation.signs 10 0x9710718490648193607270627691709196719841))).map Grid.toRows)
private def box27519_5_gram9_run0 : Option (Grid 12) := box27519_5_gram9_run0Rows.map Grid.ofRows
private theorem box27519_5_gram9_run0_eq : (box27519_5_gram8_left.bind (run row27519Orientation.signs 10 0x9710718490648193607270627691709196719841)) = box27519_5_gram9_run0 := by decide +kernel

private theorem box27519_5_gram9_run : box27519_5_gram8_left.bind (run row27519Orientation.signs 10 0x9710718490648193607270627691709196719841) = box27519_5_gram9_run0 :=
  box27519_5_gram9_run0_eq

def box27519_5_gram9 : Tree 12 := .close 10 0x9710718490648193607270627691709196719841
private theorem box27519_5_gram9_checked : box27519_5_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27519_5_gram9_run (by decide +kernel)

private def box27519_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram8_right.bind (run row27519Orientation.signs 32 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372706286917691a671827186417341963171903270974021306120a6b963946094637270627691a781967173414031719032706094706276914391967190317190))).map Grid.toRows)
private def box27519_5_gram10_run0 : Option (Grid 12) := box27519_5_gram10_run0Rows.map Grid.ofRows
private theorem box27519_5_gram10_run0_eq : (box27519_5_gram8_right.bind (run row27519Orientation.signs 32 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372706286917691a671827186417341963171903270974021306120a6b963946094637270627691a781967173414031719032706094706276914391967190317190)) = box27519_5_gram10_run0 := by decide +kernel

private def box27519_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram10_run0.bind (run row27519Orientation.signs 26 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372))).map Grid.toRows)
private def box27519_5_gram10_run32 : Option (Grid 12) := box27519_5_gram10_run32Rows.map Grid.ofRows
private theorem box27519_5_gram10_run32_eq : (box27519_5_gram10_run0.bind (run row27519Orientation.signs 26 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372)) = box27519_5_gram10_run32 := by decide +kernel

private theorem box27519_5_gram10_run : box27519_5_gram8_right.bind (run row27519Orientation.signs 58 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372706286917691a671827186417341963171903270974021306120a6b963946094637270627691a781967173414031719032706094706276914391967190317190) = box27519_5_gram10_run32 :=
  run_from_eq row27519Orientation.signs 32 26 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372706286917691a671827186417341963171903270974021306120a6b963946094637270627691a781967173414031719032706094706276914391967190317190 box27519_5_gram10_run0_eq (box27519_5_gram10_run32_eq)

def box27519_5_gram10 : Tree 12 := .close 58 0xa48784a686a5a76465b3637285a17691a681a671856153618621632171909740213061203210a6b9a1656394609465b386726372706286917691a671827186417341963171903270974021306120a6b963946094637270627691a781967173414031719032706094706276914391967190317190
private theorem box27519_5_gram10_checked : box27519_5_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27519_5_gram10_run (by decide +kernel)

def box27519_5_gram8 : Tree 12 := .split 35 0x32102130321060212130321032702130321070627691213032106094967171903270213032107062769160949671719032702130321070626094769196717190327021303210 1 9 (95320552981956) box27519_5_gram9 box27519_5_gram10
private theorem box27519_5_gram8_checked : box27519_5_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27519_5_gram8_run box27519_5_gram8_left_eq box27519_5_gram8_right_eq box27519_5_gram9_checked box27519_5_gram10_checked

private def box27519_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram7_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_5_gram11_run0 : Option (Grid 12) := box27519_5_gram11_run0Rows.map Grid.ofRows
private theorem box27519_5_gram11_run0_eq : (box27519_5_gram7_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_5_gram11_run0 := by decide +kernel

private theorem box27519_5_gram11_run : box27519_5_gram7_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_5_gram11_run0 :=
  box27519_5_gram11_run0_eq

def box27519_5_gram11 : Tree 12 := .close 1 0xba95
private theorem box27519_5_gram11_checked : box27519_5_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27519_5_gram11_run (by decide +kernel)

def box27519_5_gram7 : Tree 12 := .split 6 0x706276916094967171949841 5 9 (-59446506601808) box27519_5_gram8 box27519_5_gram11
private theorem box27519_5_gram7_checked : box27519_5_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box27519_5_gram7_run box27519_5_gram7_left_eq box27519_5_gram7_right_eq box27519_5_gram8_checked box27519_5_gram11_checked

private def box27519_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1))).map Grid.toRows)
private def box27519_5_gram12_run0 : Option (Grid 12) := box27519_5_gram12_run0Rows.map Grid.ofRows
private theorem box27519_5_gram12_run0_eq : (box27519_5_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1)) = box27519_5_gram12_run0 := by decide +kernel

private theorem box27519_5_gram12_run : box27519_5_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1) = box27519_5_gram12_run0 :=
  box27519_5_gram12_run0_eq

private def box27519_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram12_run0 0 0 5 9 (-59446506601808) false).map Grid.toRows)
private def box27519_5_gram12_left : Option (Grid 12) := box27519_5_gram12_leftRows.map Grid.ofRows
private theorem box27519_5_gram12_left_eq : splitChild? row27519Orientation.signs box27519_5_gram12_run0 0 0 5 9 (-59446506601808) false = box27519_5_gram12_left := by decide +kernel

private def box27519_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram12_run0 0 0 5 9 (-59446506601808) true).map Grid.toRows)
private def box27519_5_gram12_right : Option (Grid 12) := box27519_5_gram12_rightRows.map Grid.ofRows
private theorem box27519_5_gram12_right_eq : splitChild? row27519Orientation.signs box27519_5_gram12_run0 0 0 5 9 (-59446506601808) true = box27519_5_gram12_right := by decide +kernel

private def box27519_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram12_left.bind (run row27519Orientation.signs 11 0xa784a6b1a19384a1b8a9a3b5ba95b195a19561949153))).map Grid.toRows)
private def box27519_5_gram13_run0 : Option (Grid 12) := box27519_5_gram13_run0Rows.map Grid.ofRows
private theorem box27519_5_gram13_run0_eq : (box27519_5_gram12_left.bind (run row27519Orientation.signs 11 0xa784a6b1a19384a1b8a9a3b5ba95b195a19561949153)) = box27519_5_gram13_run0 := by decide +kernel

private theorem box27519_5_gram13_run : box27519_5_gram12_left.bind (run row27519Orientation.signs 11 0xa784a6b1a19384a1b8a9a3b5ba95b195a19561949153) = box27519_5_gram13_run0 :=
  box27519_5_gram13_run0_eq

private def box27519_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram13_run0 0 0 1 9 (156685486392681) false).map Grid.toRows)
private def box27519_5_gram13_left : Option (Grid 12) := box27519_5_gram13_leftRows.map Grid.ofRows
private theorem box27519_5_gram13_left_eq : splitChild? row27519Orientation.signs box27519_5_gram13_run0 0 0 1 9 (156685486392681) false = box27519_5_gram13_left := by decide +kernel

private def box27519_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_5_gram13_run0 0 0 1 9 (156685486392681) true).map Grid.toRows)
private def box27519_5_gram13_right : Option (Grid 12) := box27519_5_gram13_rightRows.map Grid.ofRows
private theorem box27519_5_gram13_right_eq : splitChild? row27519Orientation.signs box27519_5_gram13_run0 0 0 1 9 (156685486392681) true = box27519_5_gram13_right := by decide +kernel

private def box27519_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram13_left.bind (run row27519Orientation.signs 32 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671a761b2618641602173907190216061203210b3a9609486727062a6b182b1b8a176a1b261a3414031602121605210639471946194609481934391509140919031))).map Grid.toRows)
private def box27519_5_gram14_run0 : Option (Grid 12) := box27519_5_gram14_run0Rows.map Grid.ofRows
private theorem box27519_5_gram14_run0_eq : (box27519_5_gram13_left.bind (run row27519Orientation.signs 32 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671a761b2618641602173907190216061203210b3a9609486727062a6b182b1b8a176a1b261a3414031602121605210639471946194609481934391509140919031)) = box27519_5_gram14_run0 := by decide +kernel

private def box27519_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram14_run0.bind (run row27519Orientation.signs 32 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671))).map Grid.toRows)
private def box27519_5_gram14_run32 : Option (Grid 12) := box27519_5_gram14_run32Rows.map Grid.ofRows
private theorem box27519_5_gram14_run32_eq : (box27519_5_gram14_run0.bind (run row27519Orientation.signs 32 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671)) = box27519_5_gram14_run32 := by decide +kernel

private theorem box27519_5_gram14_run : box27519_5_gram13_left.bind (run row27519Orientation.signs 64 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671a761b2618641602173907190216061203210b3a9609486727062a6b182b1b8a176a1b261a3414031602121605210639471946194609481934391509140919031) = box27519_5_gram14_run32 :=
  run_from_eq row27519Orientation.signs 32 32 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671a761b2618641602173907190216061203210b3a9609486727062a6b182b1b8a176a1b261a3414031602121605210639471946194609481934391509140919031 box27519_5_gram14_run0_eq (box27519_5_gram14_run32_eq)

def box27519_5_gram14 : Tree 12 := .close 64 0x506160212130612032103265609465b363727681526196317190327021603210b3a973a8a3b563a4a76465b3867263727062a6b186b182b186a176a1a681a671a761b2618641602173907190216061203210b3a9609486727062a6b182b1b8a176a1b261a3414031602121605210639471946194609481934391509140919031
private theorem box27519_5_gram14_checked : box27519_5_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box27519_5_gram14_run (by decide +kernel)

private def box27519_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram13_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_5_gram15_run0 : Option (Grid 12) := box27519_5_gram15_run0Rows.map Grid.ofRows
private theorem box27519_5_gram15_run0_eq : (box27519_5_gram13_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_5_gram15_run0 := by decide +kernel

private theorem box27519_5_gram15_run : box27519_5_gram13_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_5_gram15_run0 :=
  box27519_5_gram15_run0_eq

def box27519_5_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_5_gram15_checked : box27519_5_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box27519_5_gram15_run (by decide +kernel)

def box27519_5_gram13 : Tree 12 := .split 11 0xa784a6b1a19384a1b8a9a3b5ba95b195a19561949153 1 9 (156685486392681) box27519_5_gram14 box27519_5_gram15
private theorem box27519_5_gram13_checked : box27519_5_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box27519_5_gram13_run box27519_5_gram13_left_eq box27519_5_gram13_right_eq box27519_5_gram14_checked box27519_5_gram15_checked

private def box27519_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_5_gram12_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_5_gram16_run0 : Option (Grid 12) := box27519_5_gram16_run0Rows.map Grid.ofRows
private theorem box27519_5_gram16_run0_eq : (box27519_5_gram12_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_5_gram16_run0 := by decide +kernel

private theorem box27519_5_gram16_run : box27519_5_gram12_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_5_gram16_run0 :=
  box27519_5_gram16_run0_eq

def box27519_5_gram16 : Tree 12 := .close 1 0xba95
private theorem box27519_5_gram16_checked : box27519_5_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_5_gram16_run (by decide +kernel)

def box27519_5_gram12 : Tree 12 := .split 3 0xa6b996b198a1 5 9 (-59446506601808) box27519_5_gram13 box27519_5_gram16
private theorem box27519_5_gram12_checked : box27519_5_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27519_5_gram12_run box27519_5_gram12_left_eq box27519_5_gram12_right_eq box27519_5_gram13_checked box27519_5_gram16_checked

def box27519_5_gram6 : Tree 12 := .split 1 0xba95 1 9 (132215201514674) box27519_5_gram7 box27519_5_gram12
private theorem box27519_5_gram6_checked : box27519_5_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_5_gram6_run box27519_5_gram6_left_eq box27519_5_gram6_right_eq box27519_5_gram7_checked box27519_5_gram12_checked

def box27519_5_gram0 : Tree 12 := .split 12 0xa784a1847184917484a1a184718484a1a18484a1a18484a7 5 9 (-99909458965930) box27519_5_gram1 box27519_5_gram6
private theorem box27519_5_gram0_checked : box27519_5_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_5_start = true :=
  Tree.checkToFrom_split_eq box27519_5_gram0_run box27519_5_gram0_left_eq box27519_5_gram0_right_eq box27519_5_gram1_checked box27519_5_gram6_checked

def box27519_5 : CoherenceTree 12 := .box box27519_5_gram0

theorem box27519_5_checked : box27519_5.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27519_5_gram0)
    box27519_5_start_eq box27519_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
