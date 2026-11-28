module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box06.Bounds

/-! # Gram checks for row 20987 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram0_left.bind (run row20987Orientation.signs 17 0xb0735410703250212130321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box20987_6_gram1_run0 : Option (Grid 12) := box20987_6_gram1_run0Rows.map Grid.ofRows
private theorem box20987_6_gram1_run0_eq : (box20987_6_gram0_left.bind (run row20987Orientation.signs 17 0xb0735410703250212130321021532130321021532130321021532130321021532130)) = box20987_6_gram1_run0 := by decide +kernel

private theorem box20987_6_gram1_run : box20987_6_gram0_left.bind (run row20987Orientation.signs 17 0xb0735410703250212130321021532130321021532130321021532130321021532130) = box20987_6_gram1_run0 :=
  box20987_6_gram1_run0_eq

private def box20987_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram1_run0 0 0 0 11 (-11572490276986) false).map Grid.toRows)
private def box20987_6_gram1_left : Option (Grid 12) := box20987_6_gram1_leftRows.map Grid.ofRows
private theorem box20987_6_gram1_left_eq : splitChild? row20987Orientation.signs box20987_6_gram1_run0 0 0 0 11 (-11572490276986) false = box20987_6_gram1_left := by decide +kernel

private def box20987_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram1_run0 0 0 0 11 (-11572490276986) true).map Grid.toRows)
private def box20987_6_gram1_right : Option (Grid 12) := box20987_6_gram1_rightRows.map Grid.ofRows
private theorem box20987_6_gram1_right_eq : splitChild? row20987Orientation.signs box20987_6_gram1_run0 0 0 0 11 (-11572490276986) true = box20987_6_gram1_right := by decide +kernel

private def box20987_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_6_gram2_run0 : Option (Grid 12) := box20987_6_gram2_run0Rows.map Grid.ofRows
private theorem box20987_6_gram2_run0_eq : (box20987_6_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_6_gram2_run0 := by decide +kernel

private theorem box20987_6_gram2_run : box20987_6_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_6_gram2_run0 :=
  box20987_6_gram2_run0_eq

def box20987_6_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_6_gram2_checked : box20987_6_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram2_run (by decide +kernel)

private theorem box20987_6_gram3_run : box20987_6_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_6_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_6_gram1_right

private def box20987_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram1_right 0 0 0 7 (79481859569847) false).map Grid.toRows)
private def box20987_6_gram3_left : Option (Grid 12) := box20987_6_gram3_leftRows.map Grid.ofRows
private theorem box20987_6_gram3_left_eq : splitChild? row20987Orientation.signs box20987_6_gram1_right 0 0 0 7 (79481859569847) false = box20987_6_gram3_left := by decide +kernel

private def box20987_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram1_right 0 0 0 7 (79481859569847) true).map Grid.toRows)
private def box20987_6_gram3_right : Option (Grid 12) := box20987_6_gram3_rightRows.map Grid.ofRows
private theorem box20987_6_gram3_right_eq : splitChild? row20987Orientation.signs box20987_6_gram1_right 0 0 0 7 (79481859569847) true = box20987_6_gram3_right := by decide +kernel

private def box20987_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_6_gram4_run0 : Option (Grid 12) := box20987_6_gram4_run0Rows.map Grid.ofRows
private theorem box20987_6_gram4_run0_eq : (box20987_6_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_6_gram4_run0 := by decide +kernel

private theorem box20987_6_gram4_run : box20987_6_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_6_gram4_run0 :=
  box20987_6_gram4_run0_eq

def box20987_6_gram4 : Tree 12 := .close 3 0x754154707130
private theorem box20987_6_gram4_checked : box20987_6_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram4_run (by decide +kernel)

private def box20987_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram3_right.bind (run row20987Orientation.signs 2 0xb573b370))).map Grid.toRows)
private def box20987_6_gram5_run0 : Option (Grid 12) := box20987_6_gram5_run0Rows.map Grid.ofRows
private theorem box20987_6_gram5_run0_eq : (box20987_6_gram3_right.bind (run row20987Orientation.signs 2 0xb573b370)) = box20987_6_gram5_run0 := by decide +kernel

private theorem box20987_6_gram5_run : box20987_6_gram3_right.bind (run row20987Orientation.signs 2 0xb573b370) = box20987_6_gram5_run0 :=
  box20987_6_gram5_run0_eq

private def box20987_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram5_run0 0 0 0 11 (24751225851122) false).map Grid.toRows)
private def box20987_6_gram5_left : Option (Grid 12) := box20987_6_gram5_leftRows.map Grid.ofRows
private theorem box20987_6_gram5_left_eq : splitChild? row20987Orientation.signs box20987_6_gram5_run0 0 0 0 11 (24751225851122) false = box20987_6_gram5_left := by decide +kernel

private def box20987_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram5_run0 0 0 0 11 (24751225851122) true).map Grid.toRows)
private def box20987_6_gram5_right : Option (Grid 12) := box20987_6_gram5_rightRows.map Grid.ofRows
private theorem box20987_6_gram5_right_eq : splitChild? row20987Orientation.signs box20987_6_gram5_run0 0 0 0 11 (24751225851122) true = box20987_6_gram5_right := by decide +kernel

private def box20987_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram5_left.bind (run row20987Orientation.signs 8 0x94b1b14075b991b5b475b540b430b130))).map Grid.toRows)
private def box20987_6_gram6_run0 : Option (Grid 12) := box20987_6_gram6_run0Rows.map Grid.ofRows
private theorem box20987_6_gram6_run0_eq : (box20987_6_gram5_left.bind (run row20987Orientation.signs 8 0x94b1b14075b991b5b475b540b430b130)) = box20987_6_gram6_run0 := by decide +kernel

private theorem box20987_6_gram6_run : box20987_6_gram5_left.bind (run row20987Orientation.signs 8 0x94b1b14075b991b5b475b540b430b130) = box20987_6_gram6_run0 :=
  box20987_6_gram6_run0_eq

private def box20987_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram6_run0 0 0 0 7 (105787826296273) false).map Grid.toRows)
private def box20987_6_gram6_left : Option (Grid 12) := box20987_6_gram6_leftRows.map Grid.ofRows
private theorem box20987_6_gram6_left_eq : splitChild? row20987Orientation.signs box20987_6_gram6_run0 0 0 0 7 (105787826296273) false = box20987_6_gram6_left := by decide +kernel

private def box20987_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram6_run0 0 0 0 7 (105787826296273) true).map Grid.toRows)
private def box20987_6_gram6_right : Option (Grid 12) := box20987_6_gram6_rightRows.map Grid.ofRows
private theorem box20987_6_gram6_right_eq : splitChild? row20987Orientation.signs box20987_6_gram6_run0 0 0 0 7 (105787826296273) true = box20987_6_gram6_right := by decide +kernel

private def box20987_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram6_left.bind (run row20987Orientation.signs 32 0x93a69675a37593756574a76465436372537197b0764063407140a5b975b990b797b57354715490547054b573605294b1905193415341504165705470b54075405410947591756574507454717541b4707640734071407130))).map Grid.toRows)
private def box20987_6_gram7_run0 : Option (Grid 12) := box20987_6_gram7_run0Rows.map Grid.ofRows
private theorem box20987_6_gram7_run0_eq : (box20987_6_gram6_left.bind (run row20987Orientation.signs 32 0x93a69675a37593756574a76465436372537197b0764063407140a5b975b990b797b57354715490547054b573605294b1905193415341504165705470b54075405410947591756574507454717541b4707640734071407130)) = box20987_6_gram7_run0 := by decide +kernel

private def box20987_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram7_run0.bind (run row20987Orientation.signs 12 0x93a69675a37593756574a76465436372537197b076406340))).map Grid.toRows)
private def box20987_6_gram7_run32 : Option (Grid 12) := box20987_6_gram7_run32Rows.map Grid.ofRows
private theorem box20987_6_gram7_run32_eq : (box20987_6_gram7_run0.bind (run row20987Orientation.signs 12 0x93a69675a37593756574a76465436372537197b076406340)) = box20987_6_gram7_run32 := by decide +kernel

private theorem box20987_6_gram7_run : box20987_6_gram6_left.bind (run row20987Orientation.signs 44 0x93a69675a37593756574a76465436372537197b0764063407140a5b975b990b797b57354715490547054b573605294b1905193415341504165705470b54075405410947591756574507454717541b4707640734071407130) = box20987_6_gram7_run32 :=
  run_from_eq row20987Orientation.signs 32 12 0x93a69675a37593756574a76465436372537197b0764063407140a5b975b990b797b57354715490547054b573605294b1905193415341504165705470b54075405410947591756574507454717541b4707640734071407130 box20987_6_gram7_run0_eq (box20987_6_gram7_run32_eq)

def box20987_6_gram7 : Tree 12 := .close 44 0x93a69675a37593756574a76465436372537197b0764063407140a5b975b990b797b57354715490547054b573605294b1905193415341504165705470b54075405410947591756574507454717541b4707640734071407130
private theorem box20987_6_gram7_checked : box20987_6_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram7_run (by decide +kernel)

private def box20987_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram6_right.bind (run row20987Orientation.signs 32 0x40b994b790b7905450b39753753294b154715371905132b0b3707140b430b130713075b993b894b791b5917593b470b3b573b073713273b032b0b470b370b270))).map Grid.toRows)
private def box20987_6_gram8_run0 : Option (Grid 12) := box20987_6_gram8_run0Rows.map Grid.ofRows
private theorem box20987_6_gram8_run0_eq : (box20987_6_gram6_right.bind (run row20987Orientation.signs 32 0x40b994b790b7905450b39753753294b154715371905132b0b3707140b430b130713075b993b894b791b5917593b470b3b573b073713273b032b0b470b370b270)) = box20987_6_gram8_run0 := by decide +kernel

private theorem box20987_6_gram8_run : box20987_6_gram6_right.bind (run row20987Orientation.signs 32 0x40b994b790b7905450b39753753294b154715371905132b0b3707140b430b130713075b993b894b791b5917593b470b3b573b073713273b032b0b470b370b270) = box20987_6_gram8_run0 :=
  box20987_6_gram8_run0_eq

def box20987_6_gram8 : Tree 12 := .close 32 0x40b994b790b7905450b39753753294b154715371905132b0b3707140b430b130713075b993b894b791b5917593b470b3b573b073713273b032b0b470b370b270
private theorem box20987_6_gram8_checked : box20987_6_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram8_run (by decide +kernel)

def box20987_6_gram6 : Tree 12 := .split 8 0x94b1b14075b991b5b475b540b430b130 0 7 (105787826296273) box20987_6_gram7 box20987_6_gram8
private theorem box20987_6_gram6_checked : box20987_6_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram6_run box20987_6_gram6_left_eq box20987_6_gram6_right_eq box20987_6_gram7_checked box20987_6_gram8_checked

private theorem box20987_6_gram9_run : box20987_6_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_6_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_6_gram5_right

private def box20987_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram5_right 0 0 0 7 (105787826296273) false).map Grid.toRows)
private def box20987_6_gram9_left : Option (Grid 12) := box20987_6_gram9_leftRows.map Grid.ofRows
private theorem box20987_6_gram9_left_eq : splitChild? row20987Orientation.signs box20987_6_gram5_right 0 0 0 7 (105787826296273) false = box20987_6_gram9_left := by decide +kernel

private def box20987_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram5_right 0 0 0 7 (105787826296273) true).map Grid.toRows)
private def box20987_6_gram9_right : Option (Grid 12) := box20987_6_gram9_rightRows.map Grid.ofRows
private theorem box20987_6_gram9_right_eq : splitChild? row20987Orientation.signs box20987_6_gram5_right 0 0 0 7 (105787826296273) true = box20987_6_gram9_right := by decide +kernel

private def box20987_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram9_left.bind (run row20987Orientation.signs 29 0x53b993b893759871b37093b797b591b5b5747154705487b3534150415470b5407540b340b140b1305410917550747541b470b370734071407130))).map Grid.toRows)
private def box20987_6_gram10_run0 : Option (Grid 12) := box20987_6_gram10_run0Rows.map Grid.ofRows
private theorem box20987_6_gram10_run0_eq : (box20987_6_gram9_left.bind (run row20987Orientation.signs 29 0x53b993b893759871b37093b797b591b5b5747154705487b3534150415470b5407540b340b140b1305410917550747541b470b370734071407130)) = box20987_6_gram10_run0 := by decide +kernel

private theorem box20987_6_gram10_run : box20987_6_gram9_left.bind (run row20987Orientation.signs 29 0x53b993b893759871b37093b797b591b5b5747154705487b3534150415470b5407540b340b140b1305410917550747541b470b370734071407130) = box20987_6_gram10_run0 :=
  box20987_6_gram10_run0_eq

def box20987_6_gram10 : Tree 12 := .close 29 0x53b993b893759871b37093b797b591b5b5747154705487b3534150415470b5407540b340b140b1305410917550747541b470b370734071407130
private theorem box20987_6_gram10_checked : box20987_6_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram10_run (by decide +kernel)

private def box20987_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram9_right.bind (run row20987Orientation.signs 13 0x736476406340607276406072703232b0b370b270764060727640))).map Grid.toRows)
private def box20987_6_gram11_run0 : Option (Grid 12) := box20987_6_gram11_run0Rows.map Grid.ofRows
private theorem box20987_6_gram11_run0_eq : (box20987_6_gram9_right.bind (run row20987Orientation.signs 13 0x736476406340607276406072703232b0b370b270764060727640)) = box20987_6_gram11_run0 := by decide +kernel

private theorem box20987_6_gram11_run : box20987_6_gram9_right.bind (run row20987Orientation.signs 13 0x736476406340607276406072703232b0b370b270764060727640) = box20987_6_gram11_run0 :=
  box20987_6_gram11_run0_eq

private def box20987_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram11_run0 0 0 0 11 (42913083915176) false).map Grid.toRows)
private def box20987_6_gram11_left : Option (Grid 12) := box20987_6_gram11_leftRows.map Grid.ofRows
private theorem box20987_6_gram11_left_eq : splitChild? row20987Orientation.signs box20987_6_gram11_run0 0 0 0 11 (42913083915176) false = box20987_6_gram11_left := by decide +kernel

private def box20987_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram11_run0 0 0 0 11 (42913083915176) true).map Grid.toRows)
private def box20987_6_gram11_right : Option (Grid 12) := box20987_6_gram11_rightRows.map Grid.ofRows
private theorem box20987_6_gram11_right_eq : splitChild? row20987Orientation.signs box20987_6_gram11_run0 0 0 0 11 (42913083915176) true = box20987_6_gram11_right := by decide +kernel

private def box20987_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram11_left.bind (run row20987Orientation.signs 20 0x75b9975375b973649753b5327532935132b0b370b270764093b891b5b532703232b0b370b270b130))).map Grid.toRows)
private def box20987_6_gram12_run0 : Option (Grid 12) := box20987_6_gram12_run0Rows.map Grid.ofRows
private theorem box20987_6_gram12_run0_eq : (box20987_6_gram11_left.bind (run row20987Orientation.signs 20 0x75b9975375b973649753b5327532935132b0b370b270764093b891b5b532703232b0b370b270b130)) = box20987_6_gram12_run0 := by decide +kernel

private theorem box20987_6_gram12_run : box20987_6_gram11_left.bind (run row20987Orientation.signs 20 0x75b9975375b973649753b5327532935132b0b370b270764093b891b5b532703232b0b370b270b130) = box20987_6_gram12_run0 :=
  box20987_6_gram12_run0_eq

def box20987_6_gram12 : Tree 12 := .close 20 0x75b9975375b973649753b5327532935132b0b370b270764093b891b5b532703232b0b370b270b130
private theorem box20987_6_gram12_checked : box20987_6_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram12_run (by decide +kernel)

private def box20987_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram11_right.bind (run row20987Orientation.signs 32 0x85b99871b5738463753297b17140b13091b594759175736487b3b573b5327532703232b0b370b270764063407140b13073646072713276402130703232b0b270))).map Grid.toRows)
private def box20987_6_gram13_run0 : Option (Grid 12) := box20987_6_gram13_run0Rows.map Grid.ofRows
private theorem box20987_6_gram13_run0_eq : (box20987_6_gram11_right.bind (run row20987Orientation.signs 32 0x85b99871b5738463753297b17140b13091b594759175736487b3b573b5327532703232b0b370b270764063407140b13073646072713276402130703232b0b270)) = box20987_6_gram13_run0 := by decide +kernel

private theorem box20987_6_gram13_run : box20987_6_gram11_right.bind (run row20987Orientation.signs 32 0x85b99871b5738463753297b17140b13091b594759175736487b3b573b5327532703232b0b370b270764063407140b13073646072713276402130703232b0b270) = box20987_6_gram13_run0 :=
  box20987_6_gram13_run0_eq

private def box20987_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram13_run0 0 0 0 7 (117654020549108) false).map Grid.toRows)
private def box20987_6_gram13_left : Option (Grid 12) := box20987_6_gram13_leftRows.map Grid.ofRows
private theorem box20987_6_gram13_left_eq : splitChild? row20987Orientation.signs box20987_6_gram13_run0 0 0 0 7 (117654020549108) false = box20987_6_gram13_left := by decide +kernel

private def box20987_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram13_run0 0 0 0 7 (117654020549108) true).map Grid.toRows)
private def box20987_6_gram13_right : Option (Grid 12) := box20987_6_gram13_rightRows.map Grid.ofRows
private theorem box20987_6_gram13_right_eq : splitChild? row20987Orientation.signs box20987_6_gram13_run0 0 0 0 7 (117654020549108) true = box20987_6_gram13_right := by decide +kernel

private def box20987_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram13_left.bind (run row20987Orientation.signs 24 0xb2939253937193b891b5917593b49854b57385738453b532753297b194b198715471537132b0b470b370b27073407140))).map Grid.toRows)
private def box20987_6_gram14_run0 : Option (Grid 12) := box20987_6_gram14_run0Rows.map Grid.ofRows
private theorem box20987_6_gram14_run0_eq : (box20987_6_gram13_left.bind (run row20987Orientation.signs 24 0xb2939253937193b891b5917593b49854b57385738453b532753297b194b198715471537132b0b470b370b27073407140)) = box20987_6_gram14_run0 := by decide +kernel

private theorem box20987_6_gram14_run : box20987_6_gram13_left.bind (run row20987Orientation.signs 24 0xb2939253937193b891b5917593b49854b57385738453b532753297b194b198715471537132b0b470b370b27073407140) = box20987_6_gram14_run0 :=
  box20987_6_gram14_run0_eq

def box20987_6_gram14 : Tree 12 := .close 24 0xb2939253937193b891b5917593b49854b57385738453b532753297b194b198715471537132b0b470b370b27073407140
private theorem box20987_6_gram14_checked : box20987_6_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram14_run (by decide +kernel)

private def box20987_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram13_right.bind (run row20987Orientation.signs 32 0xb39793a69675a37593756574736497b39753a762753296b15471937153719341652132b0b370b270764063407140614021306510a5b993b894b791b594752173ba636072b5327532703297b1537132b0b670b470b370b270764071407320))).map Grid.toRows)
private def box20987_6_gram15_run0 : Option (Grid 12) := box20987_6_gram15_run0Rows.map Grid.ofRows
private theorem box20987_6_gram15_run0_eq : (box20987_6_gram13_right.bind (run row20987Orientation.signs 32 0xb39793a69675a37593756574736497b39753a762753296b15471937153719341652132b0b370b270764063407140614021306510a5b993b894b791b594752173ba636072b5327532703297b1537132b0b670b470b370b270764071407320)) = box20987_6_gram15_run0 := by decide +kernel

private def box20987_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram15_run0.bind (run row20987Orientation.signs 15 0xb39793a69675a37593756574736497b39753a762753296b1547193715371))).map Grid.toRows)
private def box20987_6_gram15_run32 : Option (Grid 12) := box20987_6_gram15_run32Rows.map Grid.ofRows
private theorem box20987_6_gram15_run32_eq : (box20987_6_gram15_run0.bind (run row20987Orientation.signs 15 0xb39793a69675a37593756574736497b39753a762753296b1547193715371)) = box20987_6_gram15_run32 := by decide +kernel

private theorem box20987_6_gram15_run : box20987_6_gram13_right.bind (run row20987Orientation.signs 47 0xb39793a69675a37593756574736497b39753a762753296b15471937153719341652132b0b370b270764063407140614021306510a5b993b894b791b594752173ba636072b5327532703297b1537132b0b670b470b370b270764071407320) = box20987_6_gram15_run32 :=
  run_from_eq row20987Orientation.signs 32 15 0xb39793a69675a37593756574736497b39753a762753296b15471937153719341652132b0b370b270764063407140614021306510a5b993b894b791b594752173ba636072b5327532703297b1537132b0b670b470b370b270764071407320 box20987_6_gram15_run0_eq (box20987_6_gram15_run32_eq)

def box20987_6_gram15 : Tree 12 := .close 47 0xb39793a69675a37593756574736497b39753a762753296b15471937153719341652132b0b370b270764063407140614021306510a5b993b894b791b594752173ba636072b5327532703297b1537132b0b670b470b370b270764071407320
private theorem box20987_6_gram15_checked : box20987_6_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram15_run (by decide +kernel)

def box20987_6_gram13 : Tree 12 := .split 32 0x85b99871b5738463753297b17140b13091b594759175736487b3b573b5327532703232b0b370b270764063407140b13073646072713276402130703232b0b270 0 7 (117654020549108) box20987_6_gram14 box20987_6_gram15
private theorem box20987_6_gram13_checked : box20987_6_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram13_run box20987_6_gram13_left_eq box20987_6_gram13_right_eq box20987_6_gram14_checked box20987_6_gram15_checked

def box20987_6_gram11 : Tree 12 := .split 13 0x736476406340607276406072703232b0b370b270764060727640 0 11 (42913083915176) box20987_6_gram12 box20987_6_gram13
private theorem box20987_6_gram11_checked : box20987_6_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram11_run box20987_6_gram11_left_eq box20987_6_gram11_right_eq box20987_6_gram12_checked box20987_6_gram13_checked

def box20987_6_gram9 : Tree 12 := .split 0 0x0 0 7 (105787826296273) box20987_6_gram10 box20987_6_gram11
private theorem box20987_6_gram9_checked : box20987_6_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram9_run box20987_6_gram9_left_eq box20987_6_gram9_right_eq box20987_6_gram10_checked box20987_6_gram11_checked

def box20987_6_gram5 : Tree 12 := .split 2 0xb573b370 0 11 (24751225851122) box20987_6_gram6 box20987_6_gram9
private theorem box20987_6_gram5_checked : box20987_6_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram5_run box20987_6_gram5_left_eq box20987_6_gram5_right_eq box20987_6_gram6_checked box20987_6_gram9_checked

def box20987_6_gram3 : Tree 12 := .split 0 0x0 0 7 (79481859569847) box20987_6_gram4 box20987_6_gram5
private theorem box20987_6_gram3_checked : box20987_6_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram3_run box20987_6_gram3_left_eq box20987_6_gram3_right_eq box20987_6_gram4_checked box20987_6_gram5_checked

def box20987_6_gram1 : Tree 12 := .split 17 0xb0735410703250212130321021532130321021532130321021532130321021532130 0 11 (-11572490276986) box20987_6_gram2 box20987_6_gram3
theorem box20987_6_gram1_checked : box20987_6_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram1_run box20987_6_gram1_left_eq box20987_6_gram1_right_eq box20987_6_gram2_checked box20987_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
