module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11395_8_start : Option (Grid 12) := box11395_8_startRows.map Grid.ofRows
private theorem box11395_8_start_eq : (some (angleStart row11395Pattern row11395Cuts (206743370393976, 207112806300908))) = box11395_8_start := by decide +kernel

private def box11395_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372))).map Grid.toRows)
private def box11395_8_gram0_run0 : Option (Grid 12) := box11395_8_gram0_run0Rows.map Grid.ofRows
private theorem box11395_8_gram0_run0_eq : (box11395_8_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372)) = box11395_8_gram0_run0 := by decide +kernel

private theorem box11395_8_gram0_run : box11395_8_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372) = box11395_8_gram0_run0 :=
  box11395_8_gram0_run0_eq

private def box11395_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_run0 0 0 3 6 (61134146884544) false).map Grid.toRows)
private def box11395_8_gram0_left : Option (Grid 12) := box11395_8_gram0_leftRows.map Grid.ofRows
private theorem box11395_8_gram0_left_eq : splitChild? row11395Orientation.signs box11395_8_gram0_run0 0 0 3 6 (61134146884544) false = box11395_8_gram0_left := by decide +kernel

private def box11395_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_run0 0 0 3 6 (61134146884544) true).map Grid.toRows)
private def box11395_8_gram0_right : Option (Grid 12) := box11395_8_gram0_rightRows.map Grid.ofRows
private theorem box11395_8_gram0_right_eq : splitChild? row11395Orientation.signs box11395_8_gram0_run0 0 0 3 6 (61134146884544) true = box11395_8_gram0_right := by decide +kernel

private theorem box11395_8_gram1_run : box11395_8_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram0_left

private def box11395_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_left 0 0 3 6 (-11855182823638) false).map Grid.toRows)
private def box11395_8_gram1_left : Option (Grid 12) := box11395_8_gram1_leftRows.map Grid.ofRows
private theorem box11395_8_gram1_left_eq : splitChild? row11395Orientation.signs box11395_8_gram0_left 0 0 3 6 (-11855182823638) false = box11395_8_gram1_left := by decide +kernel

private def box11395_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_left 0 0 3 6 (-11855182823638) true).map Grid.toRows)
private def box11395_8_gram1_right : Option (Grid 12) := box11395_8_gram1_rightRows.map Grid.ofRows
private theorem box11395_8_gram1_right_eq : splitChild? row11395Orientation.signs box11395_8_gram0_left 0 0 3 6 (-11855182823638) true = box11395_8_gram1_right := by decide +kernel

private def box11395_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram1_left.bind (run row11395Orientation.signs 3 0x327676536130))).map Grid.toRows)
private def box11395_8_gram2_run0 : Option (Grid 12) := box11395_8_gram2_run0Rows.map Grid.ofRows
private theorem box11395_8_gram2_run0_eq : (box11395_8_gram1_left.bind (run row11395Orientation.signs 3 0x327676536130)) = box11395_8_gram2_run0 := by decide +kernel

private theorem box11395_8_gram2_run : box11395_8_gram1_left.bind (run row11395Orientation.signs 3 0x327676536130) = box11395_8_gram2_run0 :=
  box11395_8_gram2_run0_eq

private def box11395_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram2_run0 0 0 2 3 (60174738905351) false).map Grid.toRows)
private def box11395_8_gram2_left : Option (Grid 12) := box11395_8_gram2_leftRows.map Grid.ofRows
private theorem box11395_8_gram2_left_eq : splitChild? row11395Orientation.signs box11395_8_gram2_run0 0 0 2 3 (60174738905351) false = box11395_8_gram2_left := by decide +kernel

private def box11395_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram2_run0 0 0 2 3 (60174738905351) true).map Grid.toRows)
private def box11395_8_gram2_right : Option (Grid 12) := box11395_8_gram2_rightRows.map Grid.ofRows
private theorem box11395_8_gram2_right_eq : splitChild? row11395Orientation.signs box11395_8_gram2_run0 0 0 2 3 (60174738905351) true = box11395_8_gram2_right := by decide +kernel

private def box11395_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram2_left.bind (run row11395Orientation.signs 32 0x4210a365a5836172a0714031a062713243817081a271a031817021a7a365a58365738143a582a3726372a1726072703243818170a27672857653825365327032603282712130))).map Grid.toRows)
private def box11395_8_gram3_run0 : Option (Grid 12) := box11395_8_gram3_run0Rows.map Grid.ofRows
private theorem box11395_8_gram3_run0_eq : (box11395_8_gram2_left.bind (run row11395Orientation.signs 32 0x4210a365a5836172a0714031a062713243817081a271a031817021a7a365a58365738143a582a3726372a1726072703243818170a27672857653825365327032603282712130)) = box11395_8_gram3_run0 := by decide +kernel

private def box11395_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram3_run0.bind (run row11395Orientation.signs 3 0x4210a365a583))).map Grid.toRows)
private def box11395_8_gram3_run32 : Option (Grid 12) := box11395_8_gram3_run32Rows.map Grid.ofRows
private theorem box11395_8_gram3_run32_eq : (box11395_8_gram3_run0.bind (run row11395Orientation.signs 3 0x4210a365a583)) = box11395_8_gram3_run32 := by decide +kernel

private theorem box11395_8_gram3_run : box11395_8_gram2_left.bind (run row11395Orientation.signs 35 0x4210a365a5836172a0714031a062713243817081a271a031817021a7a365a58365738143a582a3726372a1726072703243818170a27672857653825365327032603282712130) = box11395_8_gram3_run32 :=
  run_from_eq row11395Orientation.signs 32 3 0x4210a365a5836172a0714031a062713243817081a271a031817021a7a365a58365738143a582a3726372a1726072703243818170a27672857653825365327032603282712130 box11395_8_gram3_run0_eq (box11395_8_gram3_run32_eq)

private def box11395_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram3_run32 0 0 3 6 (-45174503413620) false).map Grid.toRows)
private def box11395_8_gram3_left : Option (Grid 12) := box11395_8_gram3_leftRows.map Grid.ofRows
private theorem box11395_8_gram3_left_eq : splitChild? row11395Orientation.signs box11395_8_gram3_run32 0 0 3 6 (-45174503413620) false = box11395_8_gram3_left := by decide +kernel

private def box11395_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram3_run32 0 0 3 6 (-45174503413620) true).map Grid.toRows)
private def box11395_8_gram3_right : Option (Grid 12) := box11395_8_gram3_rightRows.map Grid.ofRows
private theorem box11395_8_gram3_right_eq : splitChild? row11395Orientation.signs box11395_8_gram3_run32 0 0 3 6 (-45174503413620) true = box11395_8_gram3_right := by decide +kernel

private def box11395_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram3_left.bind (run row11395Orientation.signs 8 0x63212130321061a721a7a27676536532))).map Grid.toRows)
private def box11395_8_gram4_run0 : Option (Grid 12) := box11395_8_gram4_run0Rows.map Grid.ofRows
private theorem box11395_8_gram4_run0_eq : (box11395_8_gram3_left.bind (run row11395Orientation.signs 8 0x63212130321061a721a7a27676536532)) = box11395_8_gram4_run0 := by decide +kernel

private theorem box11395_8_gram4_run : box11395_8_gram3_left.bind (run row11395Orientation.signs 8 0x63212130321061a721a7a27676536532) = box11395_8_gram4_run0 :=
  box11395_8_gram4_run0_eq

def box11395_8_gram4 : Tree 12 := .close 8 0x63212130321061a721a7a27676536532
private theorem box11395_8_gram4_checked : box11395_8_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram4_run (by decide +kernel)

private def box11395_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram3_right.bind (run row11395Orientation.signs 32 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130321061a7a365a583716321634253a1727132a271436164a993a861a721a7a365a583a17264327132a48096b821a7a276a076a365a58386537653645265326132))).map Grid.toRows)
private def box11395_8_gram5_run0 : Option (Grid 12) := box11395_8_gram5_run0Rows.map Grid.ofRows
private theorem box11395_8_gram5_run0_eq : (box11395_8_gram3_right.bind (run row11395Orientation.signs 32 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130321061a7a365a583716321634253a1727132a271436164a993a861a721a7a365a583a17264327132a48096b821a7a276a076a365a58386537653645265326132)) = box11395_8_gram5_run0 := by decide +kernel

private def box11395_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram5_run0.bind (run row11395Orientation.signs 32 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130))).map Grid.toRows)
private def box11395_8_gram5_run32 : Option (Grid 12) := box11395_8_gram5_run32Rows.map Grid.ofRows
private theorem box11395_8_gram5_run32_eq : (box11395_8_gram5_run0.bind (run row11395Orientation.signs 32 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130)) = box11395_8_gram5_run32 := by decide +kernel

private def box11395_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram5_run32.bind (run row11395Orientation.signs 21 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a5837163))).map Grid.toRows)
private def box11395_8_gram5_run64 : Option (Grid 12) := box11395_8_gram5_run64Rows.map Grid.ofRows
private theorem box11395_8_gram5_run64_eq : (box11395_8_gram5_run32.bind (run row11395Orientation.signs 21 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a5837163)) = box11395_8_gram5_run64 := by decide +kernel

private theorem box11395_8_gram5_run : box11395_8_gram3_right.bind (run row11395Orientation.signs 85 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130321061a7a365a583716321634253a1727132a271436164a993a861a721a7a365a583a17264327132a48096b821a7a276a076a365a58386537653645265326132) = box11395_8_gram5_run64 :=
  run_from_eq row11395Orientation.signs 32 53 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130321061a7a365a583716321634253a1727132a271436164a993a861a721a7a365a583a17264327132a48096b821a7a276a076a365a58386537653645265326132 box11395_8_gram5_run0_eq (run_from_eq row11395Orientation.signs 32 21 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130 box11395_8_gram5_run32_eq (box11395_8_gram5_run64_eq))

def box11395_8_gram5 : Tree 12 := .close 85 0x916491546154516364536543914393426532613243612130321064a961a795a692a6a4759674a583716321637653745364534253a17265326132a27143212130321064a996b861a77285a475a365a58374837163216386537653a45382534253a1726532613243212130321061a7a365a583716321634253a1727132a271436164a993a861a721a7a365a583a17264327132a48096b821a7a276a076a365a58386537653645265326132
private theorem box11395_8_gram5_checked : box11395_8_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram5_run (by decide +kernel)

def box11395_8_gram3 : Tree 12 := .split 35 0x4210a365a5836172a0714031a062713243817081a271a031817021a7a365a58365738143a582a3726372a1726072703243818170a27672857653825365327032603282712130 3 6 (-45174503413620) box11395_8_gram4 box11395_8_gram5
private theorem box11395_8_gram3_checked : box11395_8_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram3_run box11395_8_gram3_left_eq box11395_8_gram3_right_eq box11395_8_gram4_checked box11395_8_gram5_checked

private def box11395_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram6_run0 : Option (Grid 12) := box11395_8_gram6_run0Rows.map Grid.ofRows
private theorem box11395_8_gram6_run0_eq : (box11395_8_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram6_run0 := by decide +kernel

private theorem box11395_8_gram6_run : box11395_8_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram6_run0 :=
  box11395_8_gram6_run0_eq

def box11395_8_gram6 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram6_checked : box11395_8_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram6_run (by decide +kernel)

def box11395_8_gram2 : Tree 12 := .split 3 0x327676536130 2 3 (60174738905351) box11395_8_gram3 box11395_8_gram6
private theorem box11395_8_gram2_checked : box11395_8_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram2_run box11395_8_gram2_left_eq box11395_8_gram2_right_eq box11395_8_gram3_checked box11395_8_gram6_checked

private theorem box11395_8_gram7_run : box11395_8_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram1_right

private def box11395_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram1_right 0 0 2 3 (80566484855363) false).map Grid.toRows)
private def box11395_8_gram7_left : Option (Grid 12) := box11395_8_gram7_leftRows.map Grid.ofRows
private theorem box11395_8_gram7_left_eq : splitChild? row11395Orientation.signs box11395_8_gram1_right 0 0 2 3 (80566484855363) false = box11395_8_gram7_left := by decide +kernel

private def box11395_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram1_right 0 0 2 3 (80566484855363) true).map Grid.toRows)
private def box11395_8_gram7_right : Option (Grid 12) := box11395_8_gram7_rightRows.map Grid.ofRows
private theorem box11395_8_gram7_right_eq : splitChild? row11395Orientation.signs box11395_8_gram1_right 0 0 2 3 (80566484855363) true = box11395_8_gram7_right := by decide +kernel

private def box11395_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram7_left.bind (run row11395Orientation.signs 1 0x8273))).map Grid.toRows)
private def box11395_8_gram8_run0 : Option (Grid 12) := box11395_8_gram8_run0Rows.map Grid.ofRows
private theorem box11395_8_gram8_run0_eq : (box11395_8_gram7_left.bind (run row11395Orientation.signs 1 0x8273)) = box11395_8_gram8_run0 := by decide +kernel

private theorem box11395_8_gram8_run : box11395_8_gram7_left.bind (run row11395Orientation.signs 1 0x8273) = box11395_8_gram8_run0 :=
  box11395_8_gram8_run0_eq

private def box11395_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram8_run0 0 0 3 6 (24639482030453) false).map Grid.toRows)
private def box11395_8_gram8_left : Option (Grid 12) := box11395_8_gram8_leftRows.map Grid.ofRows
private theorem box11395_8_gram8_left_eq : splitChild? row11395Orientation.signs box11395_8_gram8_run0 0 0 3 6 (24639482030453) false = box11395_8_gram8_left := by decide +kernel

private def box11395_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram8_run0 0 0 3 6 (24639482030453) true).map Grid.toRows)
private def box11395_8_gram8_right : Option (Grid 12) := box11395_8_gram8_rightRows.map Grid.ofRows
private theorem box11395_8_gram8_right_eq : splitChild? row11395Orientation.signs box11395_8_gram8_run0 0 0 3 6 (24639482030453) true = box11395_8_gram8_right := by decide +kernel

private theorem box11395_8_gram9_run : box11395_8_gram8_left.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram8_left :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram8_left

private def box11395_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram8_left 0 0 2 3 (51398759626727) false).map Grid.toRows)
private def box11395_8_gram9_left : Option (Grid 12) := box11395_8_gram9_leftRows.map Grid.ofRows
private theorem box11395_8_gram9_left_eq : splitChild? row11395Orientation.signs box11395_8_gram8_left 0 0 2 3 (51398759626727) false = box11395_8_gram9_left := by decide +kernel

private def box11395_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram8_left 0 0 2 3 (51398759626727) true).map Grid.toRows)
private def box11395_8_gram9_right : Option (Grid 12) := box11395_8_gram9_rightRows.map Grid.ofRows
private theorem box11395_8_gram9_right_eq : splitChild? row11395Orientation.signs box11395_8_gram8_left 0 0 2 3 (51398759626727) true = box11395_8_gram9_right := by decide +kernel

private def box11395_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram9_left.bind (run row11395Orientation.signs 32 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170b263b372b2638143b37243817081a271b2638143b372a1724381a2718170a276b2638143b372a172713270324381a286b2767285865376538253645265322130))).map Grid.toRows)
private def box11395_8_gram10_run0 : Option (Grid 12) := box11395_8_gram10_run0Rows.map Grid.ofRows
private theorem box11395_8_gram10_run0_eq : (box11395_8_gram9_left.bind (run row11395Orientation.signs 32 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170b263b372b2638143b37243817081a271b2638143b372a1724381a2718170a276b2638143b372a172713270324381a286b2767285865376538253645265322130)) = box11395_8_gram10_run0 := by decide +kernel

private def box11395_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram10_run0.bind (run row11395Orientation.signs 32 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170))).map Grid.toRows)
private def box11395_8_gram10_run32 : Option (Grid 12) := box11395_8_gram10_run32Rows.map Grid.ofRows
private theorem box11395_8_gram10_run32_eq : (box11395_8_gram10_run0.bind (run row11395Orientation.signs 32 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170)) = box11395_8_gram10_run32 := by decide +kernel

private def box11395_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram10_run32.bind (run row11395Orientation.signs 1 0xa4b9))).map Grid.toRows)
private def box11395_8_gram10_run64 : Option (Grid 12) := box11395_8_gram10_run64Rows.map Grid.ofRows
private theorem box11395_8_gram10_run64_eq : (box11395_8_gram10_run32.bind (run row11395Orientation.signs 1 0xa4b9)) = box11395_8_gram10_run64 := by decide +kernel

private theorem box11395_8_gram10_run : box11395_8_gram9_left.bind (run row11395Orientation.signs 65 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170b263b372b2638143b37243817081a271b2638143b372a1724381a2718170a276b2638143b372a172713270324381a286b2767285865376538253645265322130) = box11395_8_gram10_run64 :=
  run_from_eq row11395Orientation.signs 32 33 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170b263b372b2638143b37243817081a271b2638143b372a1724381a2718170a276b2638143b372a172713270324381a286b2767285865376538253645265322130 box11395_8_gram10_run0_eq (run_from_eq row11395Orientation.signs 32 1 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170 box11395_8_gram10_run32_eq (box11395_8_gram10_run64_eq))

private def box11395_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram10_run64 0 0 3 6 (6392149603407) false).map Grid.toRows)
private def box11395_8_gram10_left : Option (Grid 12) := box11395_8_gram10_leftRows.map Grid.ofRows
private theorem box11395_8_gram10_left_eq : splitChild? row11395Orientation.signs box11395_8_gram10_run64 0 0 3 6 (6392149603407) false = box11395_8_gram10_left := by decide +kernel

private def box11395_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram10_run64 0 0 3 6 (6392149603407) true).map Grid.toRows)
private def box11395_8_gram10_right : Option (Grid 12) := box11395_8_gram10_rightRows.map Grid.ofRows
private theorem box11395_8_gram10_right_eq : splitChild? row11395Orientation.signs box11395_8_gram10_run64 0 0 3 6 (6392149603407) true = box11395_8_gram10_right := by decide +kernel

private def box11395_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram10_left.bind (run row11395Orientation.signs 17 0x204142314031436021406430432040b864a843654263b06386536043643260324031))).map Grid.toRows)
private def box11395_8_gram11_run0 : Option (Grid 12) := box11395_8_gram11_run0Rows.map Grid.ofRows
private theorem box11395_8_gram11_run0_eq : (box11395_8_gram10_left.bind (run row11395Orientation.signs 17 0x204142314031436021406430432040b864a843654263b06386536043643260324031)) = box11395_8_gram11_run0 := by decide +kernel

private theorem box11395_8_gram11_run : box11395_8_gram10_left.bind (run row11395Orientation.signs 17 0x204142314031436021406430432040b864a843654263b06386536043643260324031) = box11395_8_gram11_run0 :=
  box11395_8_gram11_run0_eq

def box11395_8_gram11 : Tree 12 := .close 17 0x204142314031436021406430432040b864a843654263b06386536043643260324031
private theorem box11395_8_gram11_checked : box11395_8_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram11_run (by decide +kernel)

private def box11395_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram10_right.bind (run row11395Orientation.signs 18 0x204142314031436021406430431040b864a84365b0844263b0638653b372653260324031))).map Grid.toRows)
private def box11395_8_gram12_run0 : Option (Grid 12) := box11395_8_gram12_run0Rows.map Grid.ofRows
private theorem box11395_8_gram12_run0_eq : (box11395_8_gram10_right.bind (run row11395Orientation.signs 18 0x204142314031436021406430431040b864a84365b0844263b0638653b372653260324031)) = box11395_8_gram12_run0 := by decide +kernel

private theorem box11395_8_gram12_run : box11395_8_gram10_right.bind (run row11395Orientation.signs 18 0x204142314031436021406430431040b864a84365b0844263b0638653b372653260324031) = box11395_8_gram12_run0 :=
  box11395_8_gram12_run0_eq

def box11395_8_gram12 : Tree 12 := .close 18 0x204142314031436021406430431040b864a84365b0844263b0638653b372653260324031
private theorem box11395_8_gram12_checked : box11395_8_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram12_run (by decide +kernel)

def box11395_8_gram10 : Tree 12 := .split 65 0xa4b964a84365ba72b480a4b964a8b263ba72b372b072b480a4b9b263ba72b372b072b480b084b263b372b072b480b263b372b0724031b263b372b263b37243818170b263b372b2638143b37243817081a271b2638143b372a1724381a2718170a276b2638143b372a172713270324381a286b2767285865376538253645265322130 3 6 (6392149603407) box11395_8_gram11 box11395_8_gram12
private theorem box11395_8_gram10_checked : box11395_8_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram10_run box11395_8_gram10_left_eq box11395_8_gram10_right_eq box11395_8_gram11_checked box11395_8_gram12_checked

private def box11395_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram13_run0 : Option (Grid 12) := box11395_8_gram13_run0Rows.map Grid.ofRows
private theorem box11395_8_gram13_run0_eq : (box11395_8_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram13_run0 := by decide +kernel

private theorem box11395_8_gram13_run : box11395_8_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram13_run0 :=
  box11395_8_gram13_run0_eq

def box11395_8_gram13 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram13_checked : box11395_8_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram13_run (by decide +kernel)

def box11395_8_gram9 : Tree 12 := .split 0 0x0 2 3 (51398759626727) box11395_8_gram10 box11395_8_gram13
private theorem box11395_8_gram9_checked : box11395_8_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram9_run box11395_8_gram9_left_eq box11395_8_gram9_right_eq box11395_8_gram10_checked box11395_8_gram13_checked

private def box11395_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram8_right.bind (run row11395Orientation.signs 2 0x64526532))).map Grid.toRows)
private def box11395_8_gram14_run0 : Option (Grid 12) := box11395_8_gram14_run0Rows.map Grid.ofRows
private theorem box11395_8_gram14_run0_eq : (box11395_8_gram8_right.bind (run row11395Orientation.signs 2 0x64526532)) = box11395_8_gram14_run0 := by decide +kernel

private theorem box11395_8_gram14_run : box11395_8_gram8_right.bind (run row11395Orientation.signs 2 0x64526532) = box11395_8_gram14_run0 :=
  box11395_8_gram14_run0_eq

private def box11395_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram14_run0 0 0 2 3 (51398759626727) false).map Grid.toRows)
private def box11395_8_gram14_left : Option (Grid 12) := box11395_8_gram14_leftRows.map Grid.ofRows
private theorem box11395_8_gram14_left_eq : splitChild? row11395Orientation.signs box11395_8_gram14_run0 0 0 2 3 (51398759626727) false = box11395_8_gram14_left := by decide +kernel

private def box11395_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram14_run0 0 0 2 3 (51398759626727) true).map Grid.toRows)
private def box11395_8_gram14_right : Option (Grid 12) := box11395_8_gram14_rightRows.map Grid.ofRows
private theorem box11395_8_gram14_right_eq : splitChild? row11395Orientation.signs box11395_8_gram14_run0 0 0 2 3 (51398759626727) true = box11395_8_gram14_right := by decide +kernel

private def box11395_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram14_left.bind (run row11395Orientation.signs 32 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b084b263b372b0726432a2714031b480b263b372a172b072438140318170b263b372713270324381b276728586537653825365322130))).map Grid.toRows)
private def box11395_8_gram15_run0 : Option (Grid 12) := box11395_8_gram15_run0Rows.map Grid.ofRows
private theorem box11395_8_gram15_run0_eq : (box11395_8_gram14_left.bind (run row11395Orientation.signs 32 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b084b263b372b0726432a2714031b480b263b372a172b072438140318170b263b372713270324381b276728586537653825365322130)) = box11395_8_gram15_run0 := by decide +kernel

private def box11395_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram15_run0.bind (run row11395Orientation.signs 32 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372))).map Grid.toRows)
private def box11395_8_gram15_run32 : Option (Grid 12) := box11395_8_gram15_run32Rows.map Grid.ofRows
private theorem box11395_8_gram15_run32_eq : (box11395_8_gram15_run0.bind (run row11395Orientation.signs 32 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372)) = box11395_8_gram15_run32 := by decide +kernel

private def box11395_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram15_run32.bind (run row11395Orientation.signs 15 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b263))).map Grid.toRows)
private def box11395_8_gram15_run64 : Option (Grid 12) := box11395_8_gram15_run64Rows.map Grid.ofRows
private theorem box11395_8_gram15_run64_eq : (box11395_8_gram15_run32.bind (run row11395Orientation.signs 15 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b263)) = box11395_8_gram15_run64 := by decide +kernel

private theorem box11395_8_gram15_run : box11395_8_gram14_left.bind (run row11395Orientation.signs 79 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b084b263b372b0726432a2714031b480b263b372a172b072438140318170b263b372713270324381b276728586537653825365322130) = box11395_8_gram15_run64 :=
  run_from_eq row11395Orientation.signs 32 47 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b084b263b372b0726432a2714031b480b263b372a172b072438140318170b263b372713270324381b276728586537653825365322130 box11395_8_gram15_run0_eq (run_from_eq row11395Orientation.signs 32 15 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372 box11395_8_gram15_run32_eq (box11395_8_gram15_run64_eq))

def box11395_8_gram15 : Tree 12 := .close 79 0xb320b08480b3b263b372b072b432703232414031431040b84365b084b26342634253b372b0724031b480431040b864a8b08480b3b263b372b0724031b4804310a4b940b880b3b263ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b084b263b372b0726432a2714031b480b263b372a172b072438140318170b263b372713270324381b276728586537653825365322130
private theorem box11395_8_gram15_checked : box11395_8_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram15_run (by decide +kernel)

private def box11395_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram16_run0 : Option (Grid 12) := box11395_8_gram16_run0Rows.map Grid.ofRows
private theorem box11395_8_gram16_run0_eq : (box11395_8_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram16_run0 := by decide +kernel

private theorem box11395_8_gram16_run : box11395_8_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram16_run0 :=
  box11395_8_gram16_run0_eq

def box11395_8_gram16 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram16_checked : box11395_8_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram16_run (by decide +kernel)

def box11395_8_gram14 : Tree 12 := .split 2 0x64526532 2 3 (51398759626727) box11395_8_gram15 box11395_8_gram16
private theorem box11395_8_gram14_checked : box11395_8_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11395_8_gram14_run box11395_8_gram14_left_eq box11395_8_gram14_right_eq box11395_8_gram15_checked box11395_8_gram16_checked

def box11395_8_gram8 : Tree 12 := .split 1 0x8273 3 6 (24639482030453) box11395_8_gram9 box11395_8_gram14
private theorem box11395_8_gram8_checked : box11395_8_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram8_run box11395_8_gram8_left_eq box11395_8_gram8_right_eq box11395_8_gram9_checked box11395_8_gram14_checked

private def box11395_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram17_run0 : Option (Grid 12) := box11395_8_gram17_run0Rows.map Grid.ofRows
private theorem box11395_8_gram17_run0_eq : (box11395_8_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram17_run0 := by decide +kernel

private theorem box11395_8_gram17_run : box11395_8_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram17_run0 :=
  box11395_8_gram17_run0_eq

def box11395_8_gram17 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram17_checked : box11395_8_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram17_run (by decide +kernel)

def box11395_8_gram7 : Tree 12 := .split 0 0x0 2 3 (80566484855363) box11395_8_gram8 box11395_8_gram17
private theorem box11395_8_gram7_checked : box11395_8_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_8_gram7_run box11395_8_gram7_left_eq box11395_8_gram7_right_eq box11395_8_gram8_checked box11395_8_gram17_checked

def box11395_8_gram1 : Tree 12 := .split 0 0x0 3 6 (-11855182823638) box11395_8_gram2 box11395_8_gram7
private theorem box11395_8_gram1_checked : box11395_8_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram1_run box11395_8_gram1_left_eq box11395_8_gram1_right_eq box11395_8_gram2_checked box11395_8_gram7_checked

private theorem box11395_8_gram18_run : box11395_8_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram0_right

private def box11395_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_right 0 0 3 6 (134123476592726) false).map Grid.toRows)
private def box11395_8_gram18_left : Option (Grid 12) := box11395_8_gram18_leftRows.map Grid.ofRows
private theorem box11395_8_gram18_left_eq : splitChild? row11395Orientation.signs box11395_8_gram0_right 0 0 3 6 (134123476592726) false = box11395_8_gram18_left := by decide +kernel

private def box11395_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram0_right 0 0 3 6 (134123476592726) true).map Grid.toRows)
private def box11395_8_gram18_right : Option (Grid 12) := box11395_8_gram18_rightRows.map Grid.ofRows
private theorem box11395_8_gram18_right_eq : splitChild? row11395Orientation.signs box11395_8_gram0_right 0 0 3 6 (134123476592726) true = box11395_8_gram18_right := by decide +kernel

private theorem box11395_8_gram19_run : box11395_8_gram18_left.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram18_left :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram18_left

private def box11395_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram18_left 0 0 2 3 (80566484855363) false).map Grid.toRows)
private def box11395_8_gram19_left : Option (Grid 12) := box11395_8_gram19_leftRows.map Grid.ofRows
private theorem box11395_8_gram19_left_eq : splitChild? row11395Orientation.signs box11395_8_gram18_left 0 0 2 3 (80566484855363) false = box11395_8_gram19_left := by decide +kernel

private def box11395_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram18_left 0 0 2 3 (80566484855363) true).map Grid.toRows)
private def box11395_8_gram19_right : Option (Grid 12) := box11395_8_gram19_rightRows.map Grid.ofRows
private theorem box11395_8_gram19_right_eq : splitChild? row11395Orientation.signs box11395_8_gram18_left 0 0 2 3 (80566484855363) true = box11395_8_gram19_right := by decide +kernel

private def box11395_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram19_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_8_gram20_run0 : Option (Grid 12) := box11395_8_gram20_run0Rows.map Grid.ofRows
private theorem box11395_8_gram20_run0_eq : (box11395_8_gram19_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_8_gram20_run0 := by decide +kernel

private theorem box11395_8_gram20_run : box11395_8_gram19_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_8_gram20_run0 :=
  box11395_8_gram20_run0_eq

private def box11395_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram20_run0 0 0 3 6 (97628811738635) false).map Grid.toRows)
private def box11395_8_gram20_left : Option (Grid 12) := box11395_8_gram20_leftRows.map Grid.ofRows
private theorem box11395_8_gram20_left_eq : splitChild? row11395Orientation.signs box11395_8_gram20_run0 0 0 3 6 (97628811738635) false = box11395_8_gram20_left := by decide +kernel

private def box11395_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram20_run0 0 0 3 6 (97628811738635) true).map Grid.toRows)
private def box11395_8_gram20_right : Option (Grid 12) := box11395_8_gram20_rightRows.map Grid.ofRows
private theorem box11395_8_gram20_right_eq : splitChild? row11395Orientation.signs box11395_8_gram20_run0 0 0 3 6 (97628811738635) true = box11395_8_gram20_right := by decide +kernel

private def box11395_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram20_left.bind (run row11395Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11395_8_gram21_run0 : Option (Grid 12) := box11395_8_gram21_run0Rows.map Grid.ofRows
private theorem box11395_8_gram21_run0_eq : (box11395_8_gram20_left.bind (run row11395Orientation.signs 1 0x6130)) = box11395_8_gram21_run0 := by decide +kernel

private theorem box11395_8_gram21_run : box11395_8_gram20_left.bind (run row11395Orientation.signs 1 0x6130) = box11395_8_gram21_run0 :=
  box11395_8_gram21_run0_eq

private def box11395_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram21_run0 0 0 2 3 (51398759626727) false).map Grid.toRows)
private def box11395_8_gram21_left : Option (Grid 12) := box11395_8_gram21_leftRows.map Grid.ofRows
private theorem box11395_8_gram21_left_eq : splitChild? row11395Orientation.signs box11395_8_gram21_run0 0 0 2 3 (51398759626727) false = box11395_8_gram21_left := by decide +kernel

private def box11395_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram21_run0 0 0 2 3 (51398759626727) true).map Grid.toRows)
private def box11395_8_gram21_right : Option (Grid 12) := box11395_8_gram21_rightRows.map Grid.ofRows
private theorem box11395_8_gram21_right_eq : splitChild? row11395Orientation.signs box11395_8_gram21_run0 0 0 2 3 (51398759626727) true = box11395_8_gram21_right := by decide +kernel

private def box11395_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram21_left.bind (run row11395Orientation.signs 32 0x40b8b084b263b372b0724031b480431040b8b084b263b372b072b480b263b372b072b263b3724031b263b372b263b372b2637132703243818170b376728576538253653270322130))).map Grid.toRows)
private def box11395_8_gram22_run0 : Option (Grid 12) := box11395_8_gram22_run0Rows.map Grid.ofRows
private theorem box11395_8_gram22_run0_eq : (box11395_8_gram21_left.bind (run row11395Orientation.signs 32 0x40b8b084b263b372b0724031b480431040b8b084b263b372b072b480b263b372b072b263b3724031b263b372b263b372b2637132703243818170b376728576538253653270322130)) = box11395_8_gram22_run0 := by decide +kernel

private def box11395_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram22_run0.bind (run row11395Orientation.signs 4 0x40b8b084b263b372))).map Grid.toRows)
private def box11395_8_gram22_run32 : Option (Grid 12) := box11395_8_gram22_run32Rows.map Grid.ofRows
private theorem box11395_8_gram22_run32_eq : (box11395_8_gram22_run0.bind (run row11395Orientation.signs 4 0x40b8b084b263b372)) = box11395_8_gram22_run32 := by decide +kernel

private theorem box11395_8_gram22_run : box11395_8_gram21_left.bind (run row11395Orientation.signs 36 0x40b8b084b263b372b0724031b480431040b8b084b263b372b072b480b263b372b072b263b3724031b263b372b263b372b2637132703243818170b376728576538253653270322130) = box11395_8_gram22_run32 :=
  run_from_eq row11395Orientation.signs 32 4 0x40b8b084b263b372b0724031b480431040b8b084b263b372b072b480b263b372b072b263b3724031b263b372b263b372b2637132703243818170b376728576538253653270322130 box11395_8_gram22_run0_eq (box11395_8_gram22_run32_eq)

private def box11395_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram22_run32 0 0 3 6 (79381479311589) false).map Grid.toRows)
private def box11395_8_gram22_left : Option (Grid 12) := box11395_8_gram22_leftRows.map Grid.ofRows
private theorem box11395_8_gram22_left_eq : splitChild? row11395Orientation.signs box11395_8_gram22_run32 0 0 3 6 (79381479311589) false = box11395_8_gram22_left := by decide +kernel

private def box11395_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram22_run32 0 0 3 6 (79381479311589) true).map Grid.toRows)
private def box11395_8_gram22_right : Option (Grid 12) := box11395_8_gram22_rightRows.map Grid.ofRows
private theorem box11395_8_gram22_right_eq : splitChild? row11395Orientation.signs box11395_8_gram22_run32 0 0 3 6 (79381479311589) true = box11395_8_gram22_right := by decide +kernel

private def box11395_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram22_left.bind (run row11395Orientation.signs 32 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b840b85187ba76b194b08480b3b263b063b453814376b2ba72b3724031431040b8a586a286b08480b3b563b263b06386537653b3726532613260324031b4804310))).map Grid.toRows)
private def box11395_8_gram23_run0 : Option (Grid 12) := box11395_8_gram23_run0Rows.map Grid.ofRows
private theorem box11395_8_gram23_run0_eq : (box11395_8_gram22_left.bind (run row11395Orientation.signs 32 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b840b85187ba76b194b08480b3b263b063b453814376b2ba72b3724031431040b8a586a286b08480b3b563b263b06386537653b3726532613260324031b4804310)) = box11395_8_gram23_run0 := by decide +kernel

private def box11395_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram23_run0.bind (run row11395Orientation.signs 28 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b8))).map Grid.toRows)
private def box11395_8_gram23_run32 : Option (Grid 12) := box11395_8_gram23_run32Rows.map Grid.ofRows
private theorem box11395_8_gram23_run32_eq : (box11395_8_gram23_run0.bind (run row11395Orientation.signs 28 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b8)) = box11395_8_gram23_run32 := by decide +kernel

private theorem box11395_8_gram23_run : box11395_8_gram22_left.bind (run row11395Orientation.signs 60 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b840b85187ba76b194b08480b3b263b063b453814376b2ba72b3724031431040b8a586a286b08480b3b563b263b06386537653b3726532613260324031b4804310) = box11395_8_gram23_run32 :=
  run_from_eq row11395Orientation.signs 32 28 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b840b85187ba76b194b08480b3b263b063b453814376b2ba72b3724031431040b8a586a286b08480b3b563b263b06386537653b3726532613260324031b4804310 box11395_8_gram23_run0_eq (box11395_8_gram23_run32_eq)

def box11395_8_gram23 : Tree 12 := .close 60 0xb1a9ba8691b5ba85b875a16595b451b486a4ba94a184a5648164b15464b36183b563b45384536453b5438143b372b132b4804310a4b964b840b85187ba76b194b08480b3b263b063b453814376b2ba72b3724031431040b8a586a286b08480b3b563b263b06386537653b3726532613260324031b4804310
private theorem box11395_8_gram23_checked : box11395_8_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram23_run (by decide +kernel)

private def box11395_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram22_right.bind (run row11395Orientation.signs 13 0x403140212130432042b832b643b5b875b375b573b563b3626532))).map Grid.toRows)
private def box11395_8_gram24_run0 : Option (Grid 12) := box11395_8_gram24_run0Rows.map Grid.ofRows
private theorem box11395_8_gram24_run0_eq : (box11395_8_gram22_right.bind (run row11395Orientation.signs 13 0x403140212130432042b832b643b5b875b375b573b563b3626532)) = box11395_8_gram24_run0 := by decide +kernel

private theorem box11395_8_gram24_run : box11395_8_gram22_right.bind (run row11395Orientation.signs 13 0x403140212130432042b832b643b5b875b375b573b563b3626532) = box11395_8_gram24_run0 :=
  box11395_8_gram24_run0_eq

def box11395_8_gram24 : Tree 12 := .close 13 0x403140212130432042b832b643b5b875b375b573b563b3626532
private theorem box11395_8_gram24_checked : box11395_8_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram24_run (by decide +kernel)

def box11395_8_gram22 : Tree 12 := .split 36 0x40b8b084b263b372b0724031b480431040b8b084b263b372b072b480b263b372b072b263b3724031b263b372b263b372b2637132703243818170b376728576538253653270322130 3 6 (79381479311589) box11395_8_gram23 box11395_8_gram24
private theorem box11395_8_gram22_checked : box11395_8_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram22_run box11395_8_gram22_left_eq box11395_8_gram22_right_eq box11395_8_gram23_checked box11395_8_gram24_checked

private def box11395_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram21_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram25_run0 : Option (Grid 12) := box11395_8_gram25_run0Rows.map Grid.ofRows
private theorem box11395_8_gram25_run0_eq : (box11395_8_gram21_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram25_run0 := by decide +kernel

private theorem box11395_8_gram25_run : box11395_8_gram21_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram25_run0 :=
  box11395_8_gram25_run0_eq

def box11395_8_gram25 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram25_checked : box11395_8_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram25_run (by decide +kernel)

def box11395_8_gram21 : Tree 12 := .split 1 0x6130 2 3 (51398759626727) box11395_8_gram22 box11395_8_gram25
private theorem box11395_8_gram21_checked : box11395_8_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram21_run box11395_8_gram21_left_eq box11395_8_gram21_right_eq box11395_8_gram22_checked box11395_8_gram25_checked

private def box11395_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram20_right.bind (run row11395Orientation.signs 3 0xb27676537632))).map Grid.toRows)
private def box11395_8_gram26_run0 : Option (Grid 12) := box11395_8_gram26_run0Rows.map Grid.ofRows
private theorem box11395_8_gram26_run0_eq : (box11395_8_gram20_right.bind (run row11395Orientation.signs 3 0xb27676537632)) = box11395_8_gram26_run0 := by decide +kernel

private theorem box11395_8_gram26_run : box11395_8_gram20_right.bind (run row11395Orientation.signs 3 0xb27676537632) = box11395_8_gram26_run0 :=
  box11395_8_gram26_run0_eq

private def box11395_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram26_run0 0 0 2 3 (51398759626727) false).map Grid.toRows)
private def box11395_8_gram26_left : Option (Grid 12) := box11395_8_gram26_leftRows.map Grid.ofRows
private theorem box11395_8_gram26_left_eq : splitChild? row11395Orientation.signs box11395_8_gram26_run0 0 0 2 3 (51398759626727) false = box11395_8_gram26_left := by decide +kernel

private def box11395_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram26_run0 0 0 2 3 (51398759626727) true).map Grid.toRows)
private def box11395_8_gram26_right : Option (Grid 12) := box11395_8_gram26_rightRows.map Grid.ofRows
private theorem box11395_8_gram26_right_eq : splitChild? row11395Orientation.signs box11395_8_gram26_run0 0 0 2 3 (51398759626727) true = box11395_8_gram26_right := by decide +kernel

private def box11395_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram26_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362))).map Grid.toRows)
private def box11395_8_gram27_run0 : Option (Grid 12) := box11395_8_gram27_run0Rows.map Grid.ofRows
private theorem box11395_8_gram27_run0_eq : (box11395_8_gram26_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362)) = box11395_8_gram27_run0 := by decide +kernel

private theorem box11395_8_gram27_run : box11395_8_gram26_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362) = box11395_8_gram27_run0 :=
  box11395_8_gram27_run0_eq

def box11395_8_gram27 : Tree 12 := .close 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362
private theorem box11395_8_gram27_checked : box11395_8_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram27_run (by decide +kernel)

private def box11395_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram28_run0 : Option (Grid 12) := box11395_8_gram28_run0Rows.map Grid.ofRows
private theorem box11395_8_gram28_run0_eq : (box11395_8_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram28_run0 := by decide +kernel

private theorem box11395_8_gram28_run : box11395_8_gram26_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram28_run0 :=
  box11395_8_gram28_run0_eq

def box11395_8_gram28 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram28_checked : box11395_8_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram28_run (by decide +kernel)

def box11395_8_gram26 : Tree 12 := .split 3 0xb27676537632 2 3 (51398759626727) box11395_8_gram27 box11395_8_gram28
private theorem box11395_8_gram26_checked : box11395_8_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box11395_8_gram26_run box11395_8_gram26_left_eq box11395_8_gram26_right_eq box11395_8_gram27_checked box11395_8_gram28_checked

def box11395_8_gram20 : Tree 12 := .split 3 0x728582538273 3 6 (97628811738635) box11395_8_gram21 box11395_8_gram26
private theorem box11395_8_gram20_checked : box11395_8_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram20_run box11395_8_gram20_left_eq box11395_8_gram20_right_eq box11395_8_gram21_checked box11395_8_gram26_checked

private def box11395_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram29_run0 : Option (Grid 12) := box11395_8_gram29_run0Rows.map Grid.ofRows
private theorem box11395_8_gram29_run0_eq : (box11395_8_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram29_run0 := by decide +kernel

private theorem box11395_8_gram29_run : box11395_8_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram29_run0 :=
  box11395_8_gram29_run0_eq

def box11395_8_gram29 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram29_checked : box11395_8_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram29_run (by decide +kernel)

def box11395_8_gram19 : Tree 12 := .split 0 0x0 2 3 (80566484855363) box11395_8_gram20 box11395_8_gram29
private theorem box11395_8_gram19_checked : box11395_8_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram19_run box11395_8_gram19_left_eq box11395_8_gram19_right_eq box11395_8_gram20_checked box11395_8_gram29_checked

private theorem box11395_8_gram30_run : box11395_8_gram18_right.bind (run row11395Orientation.signs 0 0x0) = box11395_8_gram18_right :=
  run_from_zero row11395Orientation.signs 0 box11395_8_gram18_right

private def box11395_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram18_right 0 0 2 3 (80566484855363) false).map Grid.toRows)
private def box11395_8_gram30_left : Option (Grid 12) := box11395_8_gram30_leftRows.map Grid.ofRows
private theorem box11395_8_gram30_left_eq : splitChild? row11395Orientation.signs box11395_8_gram18_right 0 0 2 3 (80566484855363) false = box11395_8_gram30_left := by decide +kernel

private def box11395_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram18_right 0 0 2 3 (80566484855363) true).map Grid.toRows)
private def box11395_8_gram30_right : Option (Grid 12) := box11395_8_gram30_rightRows.map Grid.ofRows
private theorem box11395_8_gram30_right_eq : splitChild? row11395Orientation.signs box11395_8_gram18_right 0 0 2 3 (80566484855363) true = box11395_8_gram30_right := by decide +kernel

private def box11395_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram30_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_8_gram31_run0 : Option (Grid 12) := box11395_8_gram31_run0Rows.map Grid.ofRows
private theorem box11395_8_gram31_run0_eq : (box11395_8_gram30_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_8_gram31_run0 := by decide +kernel

private theorem box11395_8_gram31_run : box11395_8_gram30_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_8_gram31_run0 :=
  box11395_8_gram31_run0_eq

private def box11395_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram31_run0 0 0 3 6 (170618141446817) false).map Grid.toRows)
private def box11395_8_gram31_left : Option (Grid 12) := box11395_8_gram31_leftRows.map Grid.ofRows
private theorem box11395_8_gram31_left_eq : splitChild? row11395Orientation.signs box11395_8_gram31_run0 0 0 3 6 (170618141446817) false = box11395_8_gram31_left := by decide +kernel

private def box11395_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram31_run0 0 0 3 6 (170618141446817) true).map Grid.toRows)
private def box11395_8_gram31_right : Option (Grid 12) := box11395_8_gram31_rightRows.map Grid.ofRows
private theorem box11395_8_gram31_right_eq : splitChild? row11395Orientation.signs box11395_8_gram31_run0 0 0 3 6 (170618141446817) true = box11395_8_gram31_right := by decide +kernel

private def box11395_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram31_left.bind (run row11395Orientation.signs 2 0xb2767632))).map Grid.toRows)
private def box11395_8_gram32_run0 : Option (Grid 12) := box11395_8_gram32_run0Rows.map Grid.ofRows
private theorem box11395_8_gram32_run0_eq : (box11395_8_gram31_left.bind (run row11395Orientation.signs 2 0xb2767632)) = box11395_8_gram32_run0 := by decide +kernel

private theorem box11395_8_gram32_run : box11395_8_gram31_left.bind (run row11395Orientation.signs 2 0xb2767632) = box11395_8_gram32_run0 :=
  box11395_8_gram32_run0_eq

private def box11395_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram32_run0 0 0 2 3 (51398759626727) false).map Grid.toRows)
private def box11395_8_gram32_left : Option (Grid 12) := box11395_8_gram32_leftRows.map Grid.ofRows
private theorem box11395_8_gram32_left_eq : splitChild? row11395Orientation.signs box11395_8_gram32_run0 0 0 2 3 (51398759626727) false = box11395_8_gram32_left := by decide +kernel

private def box11395_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_8_gram32_run0 0 0 2 3 (51398759626727) true).map Grid.toRows)
private def box11395_8_gram32_right : Option (Grid 12) := box11395_8_gram32_rightRows.map Grid.ofRows
private theorem box11395_8_gram32_right_eq : splitChild? row11395Orientation.signs box11395_8_gram32_run0 0 0 2 3 (51398759626727) true = box11395_8_gram32_right := by decide +kernel

private def box11395_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram32_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362))).map Grid.toRows)
private def box11395_8_gram33_run0 : Option (Grid 12) := box11395_8_gram33_run0Rows.map Grid.ofRows
private theorem box11395_8_gram33_run0_eq : (box11395_8_gram32_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362)) = box11395_8_gram33_run0 := by decide +kernel

private theorem box11395_8_gram33_run : box11395_8_gram32_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362) = box11395_8_gram33_run0 :=
  box11395_8_gram33_run0_eq

def box11395_8_gram33 : Tree 12 := .close 4 0x32b6b273b372b362
private theorem box11395_8_gram33_checked : box11395_8_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11395_8_gram33_run (by decide +kernel)

private def box11395_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram34_run0 : Option (Grid 12) := box11395_8_gram34_run0Rows.map Grid.ofRows
private theorem box11395_8_gram34_run0_eq : (box11395_8_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram34_run0 := by decide +kernel

private theorem box11395_8_gram34_run : box11395_8_gram32_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram34_run0 :=
  box11395_8_gram34_run0_eq

def box11395_8_gram34 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram34_checked : box11395_8_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram34_run (by decide +kernel)

def box11395_8_gram32 : Tree 12 := .split 2 0xb2767632 2 3 (51398759626727) box11395_8_gram33 box11395_8_gram34
private theorem box11395_8_gram32_checked : box11395_8_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram32_run box11395_8_gram32_left_eq box11395_8_gram32_right_eq box11395_8_gram33_checked box11395_8_gram34_checked

private def box11395_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram31_right.bind (run row11395Orientation.signs 1 0xa063))).map Grid.toRows)
private def box11395_8_gram35_run0 : Option (Grid 12) := box11395_8_gram35_run0Rows.map Grid.ofRows
private theorem box11395_8_gram35_run0_eq : (box11395_8_gram31_right.bind (run row11395Orientation.signs 1 0xa063)) = box11395_8_gram35_run0 := by decide +kernel

private theorem box11395_8_gram35_run : box11395_8_gram31_right.bind (run row11395Orientation.signs 1 0xa063) = box11395_8_gram35_run0 :=
  box11395_8_gram35_run0_eq

def box11395_8_gram35 : Tree 12 := .close 1 0xa063
private theorem box11395_8_gram35_checked : box11395_8_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram35_run (by decide +kernel)

def box11395_8_gram31 : Tree 12 := .split 3 0x728582538273 3 6 (170618141446817) box11395_8_gram32 box11395_8_gram35
private theorem box11395_8_gram31_checked : box11395_8_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11395_8_gram31_run box11395_8_gram31_left_eq box11395_8_gram31_right_eq box11395_8_gram32_checked box11395_8_gram35_checked

private def box11395_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_8_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_8_gram36_run0 : Option (Grid 12) := box11395_8_gram36_run0Rows.map Grid.ofRows
private theorem box11395_8_gram36_run0_eq : (box11395_8_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_8_gram36_run0 := by decide +kernel

private theorem box11395_8_gram36_run : box11395_8_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_8_gram36_run0 :=
  box11395_8_gram36_run0_eq

def box11395_8_gram36 : Tree 12 := .close 3 0x304140212130
private theorem box11395_8_gram36_checked : box11395_8_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box11395_8_gram36_run (by decide +kernel)

def box11395_8_gram30 : Tree 12 := .split 0 0x0 2 3 (80566484855363) box11395_8_gram31 box11395_8_gram36
private theorem box11395_8_gram30_checked : box11395_8_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box11395_8_gram30_run box11395_8_gram30_left_eq box11395_8_gram30_right_eq box11395_8_gram31_checked box11395_8_gram36_checked

def box11395_8_gram18 : Tree 12 := .split 0 0x0 3 6 (134123476592726) box11395_8_gram19 box11395_8_gram30
private theorem box11395_8_gram18_checked : box11395_8_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_8_gram18_run box11395_8_gram18_left_eq box11395_8_gram18_right_eq box11395_8_gram19_checked box11395_8_gram30_checked

def box11395_8_gram0 : Tree 12 := .split 6 0x3270a384a184425381436372 3 6 (61134146884544) box11395_8_gram1 box11395_8_gram18
private theorem box11395_8_gram0_checked : box11395_8_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_8_start = true :=
  Tree.checkToFrom_split_eq box11395_8_gram0_run box11395_8_gram0_left_eq box11395_8_gram0_right_eq box11395_8_gram1_checked box11395_8_gram18_checked

def box11395_8 : CoherenceTree 12 := .box box11395_8_gram0

theorem box11395_8_checked : box11395_8.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11395_8_gram0)
    box11395_8_start_eq box11395_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
