module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11968_7_start : Option (Grid 12) := box11968_7_startRows.map Grid.ofRows
private theorem box11968_7_start_eq : (some (angleStart row11968Pattern row11968Cuts (206373934487043, 206743370393976))) = box11968_7_start := by decide +kernel

private def box11968_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_start.bind (run row11968Orientation.signs 12 0xb37221303276b2637632613032766592b372976276323270))).map Grid.toRows)
private def box11968_7_gram0_run0 : Option (Grid 12) := box11968_7_gram0_run0Rows.map Grid.ofRows
private theorem box11968_7_gram0_run0_eq : (box11968_7_start.bind (run row11968Orientation.signs 12 0xb37221303276b2637632613032766592b372976276323270)) = box11968_7_gram0_run0 := by decide +kernel

private theorem box11968_7_gram0_run : box11968_7_start.bind (run row11968Orientation.signs 12 0xb37221303276b2637632613032766592b372976276323270) = box11968_7_gram0_run0 :=
  box11968_7_gram0_run0_eq

private def box11968_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram0_run0 0 0 5 11 (-109621811313622) false).map Grid.toRows)
private def box11968_7_gram0_left : Option (Grid 12) := box11968_7_gram0_leftRows.map Grid.ofRows
private theorem box11968_7_gram0_left_eq : splitChild? row11968Orientation.signs box11968_7_gram0_run0 0 0 5 11 (-109621811313622) false = box11968_7_gram0_left := by decide +kernel

private def box11968_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram0_run0 0 0 5 11 (-109621811313622) true).map Grid.toRows)
private def box11968_7_gram0_right : Option (Grid 12) := box11968_7_gram0_rightRows.map Grid.ofRows
private theorem box11968_7_gram0_right_eq : splitChild? row11968Orientation.signs box11968_7_gram0_run0 0 0 5 11 (-109621811313622) true = box11968_7_gram0_right := by decide +kernel

private def box11968_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram0_left.bind (run row11968Orientation.signs 3 0x53b7b59665b8))).map Grid.toRows)
private def box11968_7_gram1_run0 : Option (Grid 12) := box11968_7_gram1_run0Rows.map Grid.ofRows
private theorem box11968_7_gram1_run0_eq : (box11968_7_gram0_left.bind (run row11968Orientation.signs 3 0x53b7b59665b8)) = box11968_7_gram1_run0 := by decide +kernel

private theorem box11968_7_gram1_run : box11968_7_gram0_left.bind (run row11968Orientation.signs 3 0x53b7b59665b8) = box11968_7_gram1_run0 :=
  box11968_7_gram1_run0_eq

private def box11968_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram1_run0 0 0 5 6 (94790707117692) false).map Grid.toRows)
private def box11968_7_gram1_left : Option (Grid 12) := box11968_7_gram1_leftRows.map Grid.ofRows
private theorem box11968_7_gram1_left_eq : splitChild? row11968Orientation.signs box11968_7_gram1_run0 0 0 5 6 (94790707117692) false = box11968_7_gram1_left := by decide +kernel

private def box11968_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram1_run0 0 0 5 6 (94790707117692) true).map Grid.toRows)
private def box11968_7_gram1_right : Option (Grid 12) := box11968_7_gram1_rightRows.map Grid.ofRows
private theorem box11968_7_gram1_right_eq : splitChild? row11968Orientation.signs box11968_7_gram1_run0 0 0 5 6 (94790707117692) true = box11968_7_gram1_right := by decide +kernel

private def box11968_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram1_left.bind (run row11968Orientation.signs 30 0x93655362a7b8639895865386936565925362873263985386928693658265659253626398538692869365826553626398538693656592538692868265))).map Grid.toRows)
private def box11968_7_gram2_run0 : Option (Grid 12) := box11968_7_gram2_run0Rows.map Grid.ofRows
private theorem box11968_7_gram2_run0_eq : (box11968_7_gram1_left.bind (run row11968Orientation.signs 30 0x93655362a7b8639895865386936565925362873263985386928693658265659253626398538692869365826553626398538693656592538692868265)) = box11968_7_gram2_run0 := by decide +kernel

private theorem box11968_7_gram2_run : box11968_7_gram1_left.bind (run row11968Orientation.signs 30 0x93655362a7b8639895865386936565925362873263985386928693658265659253626398538692869365826553626398538693656592538692868265) = box11968_7_gram2_run0 :=
  box11968_7_gram2_run0_eq

private def box11968_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram2_run0 0 0 5 11 (-139874672757202) false).map Grid.toRows)
private def box11968_7_gram2_left : Option (Grid 12) := box11968_7_gram2_leftRows.map Grid.ofRows
private theorem box11968_7_gram2_left_eq : splitChild? row11968Orientation.signs box11968_7_gram2_run0 0 0 5 11 (-139874672757202) false = box11968_7_gram2_left := by decide +kernel

private def box11968_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram2_run0 0 0 5 11 (-139874672757202) true).map Grid.toRows)
private def box11968_7_gram2_right : Option (Grid 12) := box11968_7_gram2_rightRows.map Grid.ofRows
private theorem box11968_7_gram2_right_eq : splitChild? row11968Orientation.signs box11968_7_gram2_run0 0 0 5 11 (-139874672757202) true = box11968_7_gram2_right := by decide +kernel

private def box11968_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5))).map Grid.toRows)
private def box11968_7_gram3_run0 : Option (Grid 12) := box11968_7_gram3_run0Rows.map Grid.ofRows
private theorem box11968_7_gram3_run0_eq : (box11968_7_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5)) = box11968_7_gram3_run0 := by decide +kernel

private theorem box11968_7_gram3_run : box11968_7_gram2_left.bind (run row11968Orientation.signs 2 0x812082b5) = box11968_7_gram3_run0 :=
  box11968_7_gram3_run0_eq

def box11968_7_gram3 : Tree 12 := .close 2 0x812082b5
private theorem box11968_7_gram3_checked : box11968_7_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram3_run (by decide +kernel)

private def box11968_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram2_right.bind (run row11968Orientation.signs 29 0xa194a952a132a271a941a23121303210a3b821977285a375a275a1949783a17291725362213063985386a7b587b5a2b572953285a97597838763))).map Grid.toRows)
private def box11968_7_gram4_run0 : Option (Grid 12) := box11968_7_gram4_run0Rows.map Grid.ofRows
private theorem box11968_7_gram4_run0_eq : (box11968_7_gram2_right.bind (run row11968Orientation.signs 29 0xa194a952a132a271a941a23121303210a3b821977285a375a275a1949783a17291725362213063985386a7b587b5a2b572953285a97597838763)) = box11968_7_gram4_run0 := by decide +kernel

private theorem box11968_7_gram4_run : box11968_7_gram2_right.bind (run row11968Orientation.signs 29 0xa194a952a132a271a941a23121303210a3b821977285a375a275a1949783a17291725362213063985386a7b587b5a2b572953285a97597838763) = box11968_7_gram4_run0 :=
  box11968_7_gram4_run0_eq

def box11968_7_gram4 : Tree 12 := .close 29 0xa194a952a132a271a941a23121303210a3b821977285a375a275a1949783a17291725362213063985386a7b587b5a2b572953285a97597838763
private theorem box11968_7_gram4_checked : box11968_7_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram4_run (by decide +kernel)

def box11968_7_gram2 : Tree 12 := .split 30 0x93655362a7b8639895865386936565925362873263985386928693658265659253626398538692869365826553626398538693656592538692868265 5 11 (-139874672757202) box11968_7_gram3 box11968_7_gram4
private theorem box11968_7_gram2_checked : box11968_7_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram2_run box11968_7_gram2_left_eq box11968_7_gram2_right_eq box11968_7_gram3_checked box11968_7_gram4_checked

private def box11968_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram1_right.bind (run row11968Orientation.signs 32 0xb596a98695869286a6b5728593658265875365b853b8b896b596958687b582b5b96565b8b896b5969586b96565b8b896b965b596958665b8b896b965b5969586))).map Grid.toRows)
private def box11968_7_gram5_run0 : Option (Grid 12) := box11968_7_gram5_run0Rows.map Grid.ofRows
private theorem box11968_7_gram5_run0_eq : (box11968_7_gram1_right.bind (run row11968Orientation.signs 32 0xb596a98695869286a6b5728593658265875365b853b8b896b596958687b582b5b96565b8b896b5969586b96565b8b896b965b596958665b8b896b965b5969586)) = box11968_7_gram5_run0 := by decide +kernel

private theorem box11968_7_gram5_run : box11968_7_gram1_right.bind (run row11968Orientation.signs 32 0xb596a98695869286a6b5728593658265875365b853b8b896b596958687b582b5b96565b8b896b5969586b96565b8b896b965b596958665b8b896b965b5969586) = box11968_7_gram5_run0 :=
  box11968_7_gram5_run0_eq

private def box11968_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram5_run0 0 0 5 6 (115354823264629) false).map Grid.toRows)
private def box11968_7_gram5_left : Option (Grid 12) := box11968_7_gram5_leftRows.map Grid.ofRows
private theorem box11968_7_gram5_left_eq : splitChild? row11968Orientation.signs box11968_7_gram5_run0 0 0 5 6 (115354823264629) false = box11968_7_gram5_left := by decide +kernel

private def box11968_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram5_run0 0 0 5 6 (115354823264629) true).map Grid.toRows)
private def box11968_7_gram5_right : Option (Grid 12) := box11968_7_gram5_rightRows.map Grid.ofRows
private theorem box11968_7_gram5_right_eq : splitChild? row11968Orientation.signs box11968_7_gram5_run0 0 0 5 6 (115354823264629) true = box11968_7_gram5_right := by decide +kernel

private def box11968_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram5_left.bind (run row11968Orientation.signs 20 0x91a4a1729172a952a2712130a2b8a2b7b8969286a7b572853285b9658765b2658265a19491729732))).map Grid.toRows)
private def box11968_7_gram6_run0 : Option (Grid 12) := box11968_7_gram6_run0Rows.map Grid.ofRows
private theorem box11968_7_gram6_run0_eq : (box11968_7_gram5_left.bind (run row11968Orientation.signs 20 0x91a4a1729172a952a2712130a2b8a2b7b8969286a7b572853285b9658765b2658265a19491729732)) = box11968_7_gram6_run0 := by decide +kernel

private theorem box11968_7_gram6_run : box11968_7_gram5_left.bind (run row11968Orientation.signs 20 0x91a4a1729172a952a2712130a2b8a2b7b8969286a7b572853285b9658765b2658265a19491729732) = box11968_7_gram6_run0 :=
  box11968_7_gram6_run0_eq

def box11968_7_gram6 : Tree 12 := .close 20 0x91a4a1729172a952a2712130a2b8a2b7b8969286a7b572853285b9658765b2658265a19491729732
private theorem box11968_7_gram6_checked : box11968_7_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram6_run (by decide +kernel)

private def box11968_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_7_gram7_run0 : Option (Grid 12) := box11968_7_gram7_run0Rows.map Grid.ofRows
private theorem box11968_7_gram7_run0_eq : (box11968_7_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_7_gram7_run0 := by decide +kernel

private theorem box11968_7_gram7_run : box11968_7_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_7_gram7_run0 :=
  box11968_7_gram7_run0_eq

def box11968_7_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_7_gram7_checked : box11968_7_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram7_run (by decide +kernel)

def box11968_7_gram5 : Tree 12 := .split 32 0xb596a98695869286a6b5728593658265875365b853b8b896b596958687b582b5b96565b8b896b5969586b96565b8b896b965b596958665b8b896b965b5969586 5 6 (115354823264629) box11968_7_gram6 box11968_7_gram7
private theorem box11968_7_gram5_checked : box11968_7_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_7_gram5_run box11968_7_gram5_left_eq box11968_7_gram5_right_eq box11968_7_gram6_checked box11968_7_gram7_checked

def box11968_7_gram1 : Tree 12 := .split 3 0x53b7b59665b8 5 6 (94790707117692) box11968_7_gram2 box11968_7_gram5
private theorem box11968_7_gram1_checked : box11968_7_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram1_run box11968_7_gram1_left_eq box11968_7_gram1_right_eq box11968_7_gram2_checked box11968_7_gram5_checked

private theorem box11968_7_gram8_run : box11968_7_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_7_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_7_gram0_right

private def box11968_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram0_right 0 0 5 6 (128729686645062) false).map Grid.toRows)
private def box11968_7_gram8_left : Option (Grid 12) := box11968_7_gram8_leftRows.map Grid.ofRows
private theorem box11968_7_gram8_left_eq : splitChild? row11968Orientation.signs box11968_7_gram0_right 0 0 5 6 (128729686645062) false = box11968_7_gram8_left := by decide +kernel

private def box11968_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram0_right 0 0 5 6 (128729686645062) true).map Grid.toRows)
private def box11968_7_gram8_right : Option (Grid 12) := box11968_7_gram8_rightRows.map Grid.ofRows
private theorem box11968_7_gram8_right_eq : splitChild? row11968Orientation.signs box11968_7_gram0_right 0 0 5 6 (128729686645062) true = box11968_7_gram8_right := by decide +kernel

private def box11968_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram8_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_7_gram9_run0 : Option (Grid 12) := box11968_7_gram9_run0Rows.map Grid.ofRows
private theorem box11968_7_gram9_run0_eq : (box11968_7_gram8_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_7_gram9_run0 := by decide +kernel

private theorem box11968_7_gram9_run : box11968_7_gram8_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_7_gram9_run0 :=
  box11968_7_gram9_run0_eq

private def box11968_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram9_run0 0 0 5 11 (-65384206393201) false).map Grid.toRows)
private def box11968_7_gram9_left : Option (Grid 12) := box11968_7_gram9_leftRows.map Grid.ofRows
private theorem box11968_7_gram9_left_eq : splitChild? row11968Orientation.signs box11968_7_gram9_run0 0 0 5 11 (-65384206393201) false = box11968_7_gram9_left := by decide +kernel

private def box11968_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram9_run0 0 0 5 11 (-65384206393201) true).map Grid.toRows)
private def box11968_7_gram9_right : Option (Grid 12) := box11968_7_gram9_rightRows.map Grid.ofRows
private theorem box11968_7_gram9_right_eq : splitChild? row11968Orientation.signs box11968_7_gram9_run0 0 0 5 11 (-65384206393201) true = box11968_7_gram9_right := by decide +kernel

private def box11968_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram9_left.bind (run row11968Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box11968_7_gram10_run0 : Option (Grid 12) := box11968_7_gram10_run0Rows.map Grid.ofRows
private theorem box11968_7_gram10_run0_eq : (box11968_7_gram9_left.bind (run row11968Orientation.signs 1 0x53b8)) = box11968_7_gram10_run0 := by decide +kernel

private theorem box11968_7_gram10_run : box11968_7_gram9_left.bind (run row11968Orientation.signs 1 0x53b8) = box11968_7_gram10_run0 :=
  box11968_7_gram10_run0_eq

private def box11968_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram10_run0 0 0 5 6 (89722844770605) false).map Grid.toRows)
private def box11968_7_gram10_left : Option (Grid 12) := box11968_7_gram10_leftRows.map Grid.ofRows
private theorem box11968_7_gram10_left_eq : splitChild? row11968Orientation.signs box11968_7_gram10_run0 0 0 5 6 (89722844770605) false = box11968_7_gram10_left := by decide +kernel

private def box11968_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram10_run0 0 0 5 6 (89722844770605) true).map Grid.toRows)
private def box11968_7_gram10_right : Option (Grid 12) := box11968_7_gram10_rightRows.map Grid.ofRows
private theorem box11968_7_gram10_right_eq : splitChild? row11968Orientation.signs box11968_7_gram10_run0 0 0 5 6 (89722844770605) true = box11968_7_gram10_right := by decide +kernel

private def box11968_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram10_left.bind (run row11968Orientation.signs 32 0x76106197769560859765719270925092617250629732763271327032603290719031972193212130321063982197958692867295976593658265978387637063659291725362605297328732763270325032213063989586538692863286936582655362))).map Grid.toRows)
private def box11968_7_gram11_run0 : Option (Grid 12) := box11968_7_gram11_run0Rows.map Grid.ofRows
private theorem box11968_7_gram11_run0_eq : (box11968_7_gram10_left.bind (run row11968Orientation.signs 32 0x76106197769560859765719270925092617250629732763271327032603290719031972193212130321063982197958692867295976593658265978387637063659291725362605297328732763270325032213063989586538692863286936582655362)) = box11968_7_gram11_run0 := by decide +kernel

private def box11968_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram11_run0.bind (run row11968Orientation.signs 18 0x761061977695608597657192709250926172506297327632713270326032907190319721))).map Grid.toRows)
private def box11968_7_gram11_run32 : Option (Grid 12) := box11968_7_gram11_run32Rows.map Grid.ofRows
private theorem box11968_7_gram11_run32_eq : (box11968_7_gram11_run0.bind (run row11968Orientation.signs 18 0x761061977695608597657192709250926172506297327632713270326032907190319721)) = box11968_7_gram11_run32 := by decide +kernel

private theorem box11968_7_gram11_run : box11968_7_gram10_left.bind (run row11968Orientation.signs 50 0x76106197769560859765719270925092617250629732763271327032603290719031972193212130321063982197958692867295976593658265978387637063659291725362605297328732763270325032213063989586538692863286936582655362) = box11968_7_gram11_run32 :=
  run_from_eq row11968Orientation.signs 32 18 0x76106197769560859765719270925092617250629732763271327032603290719031972193212130321063982197958692867295976593658265978387637063659291725362605297328732763270325032213063989586538692863286936582655362 box11968_7_gram11_run0_eq (box11968_7_gram11_run32_eq)

def box11968_7_gram11 : Tree 12 := .close 50 0x76106197769560859765719270925092617250629732763271327032603290719031972193212130321063982197958692867295976593658265978387637063659291725362605297328732763270325032213063989586538692863286936582655362
private theorem box11968_7_gram11_checked : box11968_7_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram11_run (by decide +kernel)

private def box11968_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram10_right.bind (run row11968Orientation.signs 2 0x87328265))).map Grid.toRows)
private def box11968_7_gram12_run0 : Option (Grid 12) := box11968_7_gram12_run0Rows.map Grid.ofRows
private theorem box11968_7_gram12_run0_eq : (box11968_7_gram10_right.bind (run row11968Orientation.signs 2 0x87328265)) = box11968_7_gram12_run0 := by decide +kernel

private theorem box11968_7_gram12_run : box11968_7_gram10_right.bind (run row11968Orientation.signs 2 0x87328265) = box11968_7_gram12_run0 :=
  box11968_7_gram12_run0_eq

private def box11968_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram12_run0 0 0 5 11 (-87503008853412) false).map Grid.toRows)
private def box11968_7_gram12_left : Option (Grid 12) := box11968_7_gram12_leftRows.map Grid.ofRows
private theorem box11968_7_gram12_left_eq : splitChild? row11968Orientation.signs box11968_7_gram12_run0 0 0 5 11 (-87503008853412) false = box11968_7_gram12_left := by decide +kernel

private def box11968_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram12_run0 0 0 5 11 (-87503008853412) true).map Grid.toRows)
private def box11968_7_gram12_right : Option (Grid 12) := box11968_7_gram12_rightRows.map Grid.ofRows
private theorem box11968_7_gram12_right_eq : splitChild? row11968Orientation.signs box11968_7_gram12_run0 0 0 5 11 (-87503008853412) true = box11968_7_gram12_right := by decide +kernel

private def box11968_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram12_left.bind (run row11968Orientation.signs 6 0x9172978353b8a7b587b5a2b5))).map Grid.toRows)
private def box11968_7_gram13_run0 : Option (Grid 12) := box11968_7_gram13_run0Rows.map Grid.ofRows
private theorem box11968_7_gram13_run0_eq : (box11968_7_gram12_left.bind (run row11968Orientation.signs 6 0x9172978353b8a7b587b5a2b5)) = box11968_7_gram13_run0 := by decide +kernel

private theorem box11968_7_gram13_run : box11968_7_gram12_left.bind (run row11968Orientation.signs 6 0x9172978353b8a7b587b5a2b5) = box11968_7_gram13_run0 :=
  box11968_7_gram13_run0_eq

private def box11968_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram13_run0 0 0 5 6 (109226265707833) false).map Grid.toRows)
private def box11968_7_gram13_left : Option (Grid 12) := box11968_7_gram13_leftRows.map Grid.ofRows
private theorem box11968_7_gram13_left_eq : splitChild? row11968Orientation.signs box11968_7_gram13_run0 0 0 5 6 (109226265707833) false = box11968_7_gram13_left := by decide +kernel

private def box11968_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram13_run0 0 0 5 6 (109226265707833) true).map Grid.toRows)
private def box11968_7_gram13_right : Option (Grid 12) := box11968_7_gram13_rightRows.map Grid.ofRows
private theorem box11968_7_gram13_right_eq : splitChild? row11968Orientation.signs box11968_7_gram13_run0 0 0 5 6 (109226265707833) true = box11968_7_gram13_right := by decide +kernel

private def box11968_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram13_left.bind (run row11968Orientation.signs 25 0x61a7619791a4a194a17291726172973297212130321021977285a975976597328732958692863286a6b58765936582655362))).map Grid.toRows)
private def box11968_7_gram14_run0 : Option (Grid 12) := box11968_7_gram14_run0Rows.map Grid.ofRows
private theorem box11968_7_gram14_run0_eq : (box11968_7_gram13_left.bind (run row11968Orientation.signs 25 0x61a7619791a4a194a17291726172973297212130321021977285a975976597328732958692863286a6b58765936582655362)) = box11968_7_gram14_run0 := by decide +kernel

private theorem box11968_7_gram14_run : box11968_7_gram13_left.bind (run row11968Orientation.signs 25 0x61a7619791a4a194a17291726172973297212130321021977285a975976597328732958692863286a6b58765936582655362) = box11968_7_gram14_run0 :=
  box11968_7_gram14_run0_eq

def box11968_7_gram14 : Tree 12 := .close 25 0x61a7619791a4a194a17291726172973297212130321021977285a975976597328732958692863286a6b58765936582655362
private theorem box11968_7_gram14_checked : box11968_7_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram14_run (by decide +kernel)

private def box11968_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram13_right.bind (run row11968Orientation.signs 25 0x93212130321021a7219791a4a19497b29372a172917297329721a9869286a6b5a2857285a875b965976587659365b2658265))).map Grid.toRows)
private def box11968_7_gram15_run0 : Option (Grid 12) := box11968_7_gram15_run0Rows.map Grid.ofRows
private theorem box11968_7_gram15_run0_eq : (box11968_7_gram13_right.bind (run row11968Orientation.signs 25 0x93212130321021a7219791a4a19497b29372a172917297329721a9869286a6b5a2857285a875b965976587659365b2658265)) = box11968_7_gram15_run0 := by decide +kernel

private theorem box11968_7_gram15_run : box11968_7_gram13_right.bind (run row11968Orientation.signs 25 0x93212130321021a7219791a4a19497b29372a172917297329721a9869286a6b5a2857285a875b965976587659365b2658265) = box11968_7_gram15_run0 :=
  box11968_7_gram15_run0_eq

def box11968_7_gram15 : Tree 12 := .close 25 0x93212130321021a7219791a4a19497b29372a172917297329721a9869286a6b5a2857285a875b965976587659365b2658265
private theorem box11968_7_gram15_checked : box11968_7_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram15_run (by decide +kernel)

def box11968_7_gram13 : Tree 12 := .split 6 0x9172978353b8a7b587b5a2b5 5 6 (109226265707833) box11968_7_gram14 box11968_7_gram15
private theorem box11968_7_gram13_checked : box11968_7_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram13_run box11968_7_gram13_left_eq box11968_7_gram13_right_eq box11968_7_gram14_checked box11968_7_gram15_checked

private def box11968_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram12_right.bind (run row11968Orientation.signs 2 0xa7b587b5))).map Grid.toRows)
private def box11968_7_gram16_run0 : Option (Grid 12) := box11968_7_gram16_run0Rows.map Grid.ofRows
private theorem box11968_7_gram16_run0_eq : (box11968_7_gram12_right.bind (run row11968Orientation.signs 2 0xa7b587b5)) = box11968_7_gram16_run0 := by decide +kernel

private theorem box11968_7_gram16_run : box11968_7_gram12_right.bind (run row11968Orientation.signs 2 0xa7b587b5) = box11968_7_gram16_run0 :=
  box11968_7_gram16_run0_eq

private def box11968_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram16_run0 0 0 5 6 (109226265707833) false).map Grid.toRows)
private def box11968_7_gram16_left : Option (Grid 12) := box11968_7_gram16_leftRows.map Grid.ofRows
private theorem box11968_7_gram16_left_eq : splitChild? row11968Orientation.signs box11968_7_gram16_run0 0 0 5 6 (109226265707833) false = box11968_7_gram16_left := by decide +kernel

private def box11968_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram16_run0 0 0 5 6 (109226265707833) true).map Grid.toRows)
private def box11968_7_gram16_right : Option (Grid 12) := box11968_7_gram16_rightRows.map Grid.ofRows
private theorem box11968_7_gram16_right_eq : splitChild? row11968Orientation.signs box11968_7_gram16_run0 0 0 5 6 (109226265707833) true = box11968_7_gram16_right := by decide +kernel

private def box11968_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram16_left.bind (run row11968Orientation.signs 28 0x923193212130321021a72197a1949783937291729721213032102197a975976593659783958653869286a2b5b28572858765936582655362))).map Grid.toRows)
private def box11968_7_gram17_run0 : Option (Grid 12) := box11968_7_gram17_run0Rows.map Grid.ofRows
private theorem box11968_7_gram17_run0_eq : (box11968_7_gram16_left.bind (run row11968Orientation.signs 28 0x923193212130321021a72197a1949783937291729721213032102197a975976593659783958653869286a2b5b28572858765936582655362)) = box11968_7_gram17_run0 := by decide +kernel

private theorem box11968_7_gram17_run : box11968_7_gram16_left.bind (run row11968Orientation.signs 28 0x923193212130321021a72197a1949783937291729721213032102197a975976593659783958653869286a2b5b28572858765936582655362) = box11968_7_gram17_run0 :=
  box11968_7_gram17_run0_eq

def box11968_7_gram17 : Tree 12 := .close 28 0x923193212130321021a72197a1949783937291729721213032102197a975976593659783958653869286a2b5b28572858765936582655362
private theorem box11968_7_gram17_checked : box11968_7_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram17_run (by decide +kernel)

private def box11968_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram16_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a1949372a952a2719721a2b5a19497839172a95297529586b2869286a2857285a875876593658265))).map Grid.toRows)
private def box11968_7_gram18_run0 : Option (Grid 12) := box11968_7_gram18_run0Rows.map Grid.ofRows
private theorem box11968_7_gram18_run0_eq : (box11968_7_gram16_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a1949372a952a2719721a2b5a19497839172a95297529586b2869286a2857285a875876593658265)) = box11968_7_gram18_run0 := by decide +kernel

private theorem box11968_7_gram18_run : box11968_7_gram16_right.bind (run row11968Orientation.signs 26 0x93212130321021a7219791a4a1949372a952a2719721a2b5a19497839172a95297529586b2869286a2857285a875876593658265) = box11968_7_gram18_run0 :=
  box11968_7_gram18_run0_eq

def box11968_7_gram18 : Tree 12 := .close 26 0x93212130321021a7219791a4a1949372a952a2719721a2b5a19497839172a95297529586b2869286a2857285a875876593658265
private theorem box11968_7_gram18_checked : box11968_7_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram18_run (by decide +kernel)

def box11968_7_gram16 : Tree 12 := .split 2 0xa7b587b5 5 6 (109226265707833) box11968_7_gram17 box11968_7_gram18
private theorem box11968_7_gram16_checked : box11968_7_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_7_gram16_run box11968_7_gram16_left_eq box11968_7_gram16_right_eq box11968_7_gram17_checked box11968_7_gram18_checked

def box11968_7_gram12 : Tree 12 := .split 2 0x87328265 5 11 (-87503008853412) box11968_7_gram13 box11968_7_gram16
private theorem box11968_7_gram12_checked : box11968_7_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_7_gram12_run box11968_7_gram12_left_eq box11968_7_gram12_right_eq box11968_7_gram13_checked box11968_7_gram16_checked

def box11968_7_gram10 : Tree 12 := .split 1 0x53b8 5 6 (89722844770605) box11968_7_gram11 box11968_7_gram12
private theorem box11968_7_gram10_checked : box11968_7_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram10_run box11968_7_gram10_left_eq box11968_7_gram10_right_eq box11968_7_gram11_checked box11968_7_gram12_checked

private def box11968_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram9_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5))).map Grid.toRows)
private def box11968_7_gram19_run0 : Option (Grid 12) := box11968_7_gram19_run0Rows.map Grid.ofRows
private theorem box11968_7_gram19_run0_eq : (box11968_7_gram9_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5)) = box11968_7_gram19_run0 := by decide +kernel

private theorem box11968_7_gram19_run : box11968_7_gram9_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5) = box11968_7_gram19_run0 :=
  box11968_7_gram19_run0_eq

def box11968_7_gram19 : Tree 12 := .close 3 0xa7b5b5a7a7b5
private theorem box11968_7_gram19_checked : box11968_7_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram19_run (by decide +kernel)

def box11968_7_gram9 : Tree 12 := .split 1 0x5362 5 11 (-65384206393201) box11968_7_gram10 box11968_7_gram19
private theorem box11968_7_gram9_checked : box11968_7_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram9_run box11968_7_gram9_left_eq box11968_7_gram9_right_eq box11968_7_gram10_checked box11968_7_gram19_checked

private def box11968_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram8_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_7_gram20_run0 : Option (Grid 12) := box11968_7_gram20_run0Rows.map Grid.ofRows
private theorem box11968_7_gram20_run0_eq : (box11968_7_gram8_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_7_gram20_run0 := by decide +kernel

private theorem box11968_7_gram20_run : box11968_7_gram8_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_7_gram20_run0 :=
  box11968_7_gram20_run0_eq

private def box11968_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram20_run0 0 0 5 11 (-65384206393201) false).map Grid.toRows)
private def box11968_7_gram20_left : Option (Grid 12) := box11968_7_gram20_leftRows.map Grid.ofRows
private theorem box11968_7_gram20_left_eq : splitChild? row11968Orientation.signs box11968_7_gram20_run0 0 0 5 11 (-65384206393201) false = box11968_7_gram20_left := by decide +kernel

private def box11968_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram20_run0 0 0 5 11 (-65384206393201) true).map Grid.toRows)
private def box11968_7_gram20_right : Option (Grid 12) := box11968_7_gram20_rightRows.map Grid.ofRows
private theorem box11968_7_gram20_right_eq : splitChild? row11968Orientation.signs box11968_7_gram20_run0 0 0 5 11 (-65384206393201) true = box11968_7_gram20_right := by decide +kernel

private theorem box11968_7_gram21_run : box11968_7_gram20_left.bind (run row11968Orientation.signs 0 0x0) = box11968_7_gram20_left :=
  run_from_zero row11968Orientation.signs 0 box11968_7_gram20_left

private def box11968_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram20_left 0 0 5 6 (152432216797732) false).map Grid.toRows)
private def box11968_7_gram21_left : Option (Grid 12) := box11968_7_gram21_leftRows.map Grid.ofRows
private theorem box11968_7_gram21_left_eq : splitChild? row11968Orientation.signs box11968_7_gram20_left 0 0 5 6 (152432216797732) false = box11968_7_gram21_left := by decide +kernel

private def box11968_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram20_left 0 0 5 6 (152432216797732) true).map Grid.toRows)
private def box11968_7_gram21_right : Option (Grid 12) := box11968_7_gram21_rightRows.map Grid.ofRows
private theorem box11968_7_gram21_right_eq : splitChild? row11968Orientation.signs box11968_7_gram20_left 0 0 5 6 (152432216797732) true = box11968_7_gram21_right := by decide +kernel

private def box11968_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265))).map Grid.toRows)
private def box11968_7_gram22_run0 : Option (Grid 12) := box11968_7_gram22_run0Rows.map Grid.ofRows
private theorem box11968_7_gram22_run0_eq : (box11968_7_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265)) = box11968_7_gram22_run0 := by decide +kernel

private theorem box11968_7_gram22_run : box11968_7_gram21_left.bind (run row11968Orientation.signs 5 0x9586b2869286a2858265) = box11968_7_gram22_run0 :=
  box11968_7_gram22_run0_eq

private def box11968_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram22_run0 0 0 5 11 (-86709315665467) false).map Grid.toRows)
private def box11968_7_gram22_left : Option (Grid 12) := box11968_7_gram22_leftRows.map Grid.ofRows
private theorem box11968_7_gram22_left_eq : splitChild? row11968Orientation.signs box11968_7_gram22_run0 0 0 5 11 (-86709315665467) false = box11968_7_gram22_left := by decide +kernel

private def box11968_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_7_gram22_run0 0 0 5 11 (-86709315665467) true).map Grid.toRows)
private def box11968_7_gram22_right : Option (Grid 12) := box11968_7_gram22_rightRows.map Grid.ofRows
private theorem box11968_7_gram22_right_eq : splitChild? row11968Orientation.signs box11968_7_gram22_run0 0 0 5 11 (-86709315665467) true = box11968_7_gram22_right := by decide +kernel

private def box11968_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram22_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_7_gram23_run0 : Option (Grid 12) := box11968_7_gram23_run0Rows.map Grid.ofRows
private theorem box11968_7_gram23_run0_eq : (box11968_7_gram22_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_7_gram23_run0 := by decide +kernel

private theorem box11968_7_gram23_run : box11968_7_gram22_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_7_gram23_run0 :=
  box11968_7_gram23_run0_eq

def box11968_7_gram23 : Tree 12 := .close 1 0xb065
private theorem box11968_7_gram23_checked : box11968_7_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box11968_7_gram23_run (by decide +kernel)

private def box11968_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram22_right.bind (run row11968Orientation.signs 19 0xa3212130321021a7a194a952a271a375a19491725362213097b6a9863276a7b5a6b576b5a2b5))).map Grid.toRows)
private def box11968_7_gram24_run0 : Option (Grid 12) := box11968_7_gram24_run0Rows.map Grid.ofRows
private theorem box11968_7_gram24_run0_eq : (box11968_7_gram22_right.bind (run row11968Orientation.signs 19 0xa3212130321021a7a194a952a271a375a19491725362213097b6a9863276a7b5a6b576b5a2b5)) = box11968_7_gram24_run0 := by decide +kernel

private theorem box11968_7_gram24_run : box11968_7_gram22_right.bind (run row11968Orientation.signs 19 0xa3212130321021a7a194a952a271a375a19491725362213097b6a9863276a7b5a6b576b5a2b5) = box11968_7_gram24_run0 :=
  box11968_7_gram24_run0_eq

def box11968_7_gram24 : Tree 12 := .close 19 0xa3212130321021a7a194a952a271a375a19491725362213097b6a9863276a7b5a6b576b5a2b5
private theorem box11968_7_gram24_checked : box11968_7_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram24_run (by decide +kernel)

def box11968_7_gram22 : Tree 12 := .split 5 0x9586b2869286a2858265 5 11 (-86709315665467) box11968_7_gram23 box11968_7_gram24
private theorem box11968_7_gram22_checked : box11968_7_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram22_run box11968_7_gram22_left_eq box11968_7_gram22_right_eq box11968_7_gram23_checked box11968_7_gram24_checked

private def box11968_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram21_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_7_gram25_run0 : Option (Grid 12) := box11968_7_gram25_run0Rows.map Grid.ofRows
private theorem box11968_7_gram25_run0_eq : (box11968_7_gram21_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_7_gram25_run0 := by decide +kernel

private theorem box11968_7_gram25_run : box11968_7_gram21_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_7_gram25_run0 :=
  box11968_7_gram25_run0_eq

def box11968_7_gram25 : Tree 12 := .close 1 0xb065
private theorem box11968_7_gram25_checked : box11968_7_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram25_run (by decide +kernel)

def box11968_7_gram21 : Tree 12 := .split 0 0x0 5 6 (152432216797732) box11968_7_gram22 box11968_7_gram25
private theorem box11968_7_gram21_checked : box11968_7_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11968_7_gram21_run box11968_7_gram21_left_eq box11968_7_gram21_right_eq box11968_7_gram22_checked box11968_7_gram25_checked

private def box11968_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_7_gram20_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5))).map Grid.toRows)
private def box11968_7_gram26_run0 : Option (Grid 12) := box11968_7_gram26_run0Rows.map Grid.ofRows
private theorem box11968_7_gram26_run0_eq : (box11968_7_gram20_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5)) = box11968_7_gram26_run0 := by decide +kernel

private theorem box11968_7_gram26_run : box11968_7_gram20_right.bind (run row11968Orientation.signs 3 0xa7b5b5a7a7b5) = box11968_7_gram26_run0 :=
  box11968_7_gram26_run0_eq

def box11968_7_gram26 : Tree 12 := .close 3 0xa7b5b5a7a7b5
private theorem box11968_7_gram26_checked : box11968_7_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_7_gram26_run (by decide +kernel)

def box11968_7_gram20 : Tree 12 := .split 1 0x5376 5 11 (-65384206393201) box11968_7_gram21 box11968_7_gram26
private theorem box11968_7_gram20_checked : box11968_7_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_7_gram20_run box11968_7_gram20_left_eq box11968_7_gram20_right_eq box11968_7_gram21_checked box11968_7_gram26_checked

def box11968_7_gram8 : Tree 12 := .split 0 0x0 5 6 (128729686645062) box11968_7_gram9 box11968_7_gram20
private theorem box11968_7_gram8_checked : box11968_7_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_7_gram8_run box11968_7_gram8_left_eq box11968_7_gram8_right_eq box11968_7_gram9_checked box11968_7_gram20_checked

def box11968_7_gram0 : Tree 12 := .split 12 0xb37221303276b2637632613032766592b372976276323270 5 11 (-109621811313622) box11968_7_gram1 box11968_7_gram8
private theorem box11968_7_gram0_checked : box11968_7_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_7_start = true :=
  Tree.checkToFrom_split_eq box11968_7_gram0_run box11968_7_gram0_left_eq box11968_7_gram0_right_eq box11968_7_gram1_checked box11968_7_gram8_checked

def box11968_7 : CoherenceTree 12 := .box box11968_7_gram0

theorem box11968_7_checked : box11968_7.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11968_7_gram0)
    box11968_7_start_eq box11968_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
