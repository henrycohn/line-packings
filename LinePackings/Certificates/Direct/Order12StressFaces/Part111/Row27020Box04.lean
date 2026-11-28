module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27020_4_start : Option (Grid 12) := box27020_4_startRows.map Grid.ofRows
private theorem box27020_4_start_eq : (some (angleStart row27020Pattern row27020Cuts (205265626766245, 205635062673177))) = box27020_4_start := by decide +kernel

private def box27020_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_start.bind (run row27020Orientation.signs 22 0x93412150b495915450415021215054105491504150212150915498a15491b195927591545043a15261525491))).map Grid.toRows)
private def box27020_4_gram0_run0 : Option (Grid 12) := box27020_4_gram0_run0Rows.map Grid.ofRows
private theorem box27020_4_gram0_run0_eq : (box27020_4_start.bind (run row27020Orientation.signs 22 0x93412150b495915450415021215054105491504150212150915498a15491b195927591545043a15261525491)) = box27020_4_gram0_run0 := by decide +kernel

private theorem box27020_4_gram0_run : box27020_4_start.bind (run row27020Orientation.signs 22 0x93412150b495915450415021215054105491504150212150915498a15491b195927591545043a15261525491) = box27020_4_gram0_run0 :=
  box27020_4_gram0_run0_eq

private def box27020_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram0_run0 0 0 1 7 (-111849980713815) false).map Grid.toRows)
private def box27020_4_gram0_left : Option (Grid 12) := box27020_4_gram0_leftRows.map Grid.ofRows
private theorem box27020_4_gram0_left_eq : splitChild? row27020Orientation.signs box27020_4_gram0_run0 0 0 1 7 (-111849980713815) false = box27020_4_gram0_left := by decide +kernel

private def box27020_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram0_run0 0 0 1 7 (-111849980713815) true).map Grid.toRows)
private def box27020_4_gram0_right : Option (Grid 12) := box27020_4_gram0_rightRows.map Grid.ofRows
private theorem box27020_4_gram0_right_eq : splitChild? row27020Orientation.signs box27020_4_gram0_run0 0 0 1 7 (-111849980713815) true = box27020_4_gram0_right := by decide +kernel

private def box27020_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram0_left.bind (run row27020Orientation.signs 32 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130541032103295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210))).map Grid.toRows)
private def box27020_4_gram1_run0 : Option (Grid 12) := box27020_4_gram1_run0Rows.map Grid.ofRows
private theorem box27020_4_gram1_run0_eq : (box27020_4_gram0_left.bind (run row27020Orientation.signs 32 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130541032103295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210)) = box27020_4_gram1_run0 := by decide +kernel

private def box27020_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram1_run0.bind (run row27020Orientation.signs 29 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130))).map Grid.toRows)
private def box27020_4_gram1_run32 : Option (Grid 12) := box27020_4_gram1_run32Rows.map Grid.ofRows
private theorem box27020_4_gram1_run32_eq : (box27020_4_gram1_run0.bind (run row27020Orientation.signs 29 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130)) = box27020_4_gram1_run32 := by decide +kernel

private theorem box27020_4_gram1_run : box27020_4_gram0_left.bind (run row27020Orientation.signs 61 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130541032103295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210) = box27020_4_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 29 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130541032103295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210 box27020_4_gram1_run0_eq (box27020_4_gram1_run32_eq)

def box27020_4_gram1 : Tree 12 := .close 61 0x312021a992b6329592539143935296819341321092b6b2539143b37293529341734121303210b5973295b3949753b25391439352745193412130541032103295b394914393412130329591439341b597b387914393529341734192a6a175914393527451713061b896a7a287b18792a6a286a781827170413210
private theorem box27020_4_gram1_checked : box27020_4_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram1_run (by decide +kernel)

private def box27020_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram0_right.bind (run row27020Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27020_4_gram2_run0 : Option (Grid 12) := box27020_4_gram2_run0Rows.map Grid.ofRows
private theorem box27020_4_gram2_run0_eq : (box27020_4_gram0_right.bind (run row27020Orientation.signs 1 0x3210)) = box27020_4_gram2_run0 := by decide +kernel

private theorem box27020_4_gram2_run : box27020_4_gram0_right.bind (run row27020Orientation.signs 1 0x3210) = box27020_4_gram2_run0 :=
  box27020_4_gram2_run0_eq

private def box27020_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram2_run0 0 0 3 7 (101004760933428) false).map Grid.toRows)
private def box27020_4_gram2_left : Option (Grid 12) := box27020_4_gram2_leftRows.map Grid.ofRows
private theorem box27020_4_gram2_left_eq : splitChild? row27020Orientation.signs box27020_4_gram2_run0 0 0 3 7 (101004760933428) false = box27020_4_gram2_left := by decide +kernel

private def box27020_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram2_run0 0 0 3 7 (101004760933428) true).map Grid.toRows)
private def box27020_4_gram2_right : Option (Grid 12) := box27020_4_gram2_rightRows.map Grid.ofRows
private theorem box27020_4_gram2_right_eq : splitChild? row27020Orientation.signs box27020_4_gram2_run0 0 0 3 7 (101004760933428) true = box27020_4_gram2_right := by decide +kernel

private def box27020_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_4_gram3_run0 : Option (Grid 12) := box27020_4_gram3_run0Rows.map Grid.ofRows
private theorem box27020_4_gram3_run0_eq : (box27020_4_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_4_gram3_run0 := by decide +kernel

private theorem box27020_4_gram3_run : box27020_4_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_4_gram3_run0 :=
  box27020_4_gram3_run0_eq

private def box27020_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram3_run0 0 0 1 7 (-64957439734134) false).map Grid.toRows)
private def box27020_4_gram3_left : Option (Grid 12) := box27020_4_gram3_leftRows.map Grid.ofRows
private theorem box27020_4_gram3_left_eq : splitChild? row27020Orientation.signs box27020_4_gram3_run0 0 0 1 7 (-64957439734134) false = box27020_4_gram3_left := by decide +kernel

private def box27020_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram3_run0 0 0 1 7 (-64957439734134) true).map Grid.toRows)
private def box27020_4_gram3_right : Option (Grid 12) := box27020_4_gram3_rightRows.map Grid.ofRows
private theorem box27020_4_gram3_right_eq : splitChild? row27020Orientation.signs box27020_4_gram3_run0 0 0 1 7 (-64957439734134) true = box27020_4_gram3_right := by decide +kernel

private def box27020_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451))).map Grid.toRows)
private def box27020_4_gram4_run0 : Option (Grid 12) := box27020_4_gram4_run0Rows.map Grid.ofRows
private theorem box27020_4_gram4_run0_eq : (box27020_4_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451)) = box27020_4_gram4_run0 := by decide +kernel

private theorem box27020_4_gram4_run : box27020_4_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451) = box27020_4_gram4_run0 :=
  box27020_4_gram4_run0_eq

private def box27020_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram4_run0 0 0 3 7 (59454850430669) false).map Grid.toRows)
private def box27020_4_gram4_left : Option (Grid 12) := box27020_4_gram4_leftRows.map Grid.ofRows
private theorem box27020_4_gram4_left_eq : splitChild? row27020Orientation.signs box27020_4_gram4_run0 0 0 3 7 (59454850430669) false = box27020_4_gram4_left := by decide +kernel

private def box27020_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram4_run0 0 0 3 7 (59454850430669) true).map Grid.toRows)
private def box27020_4_gram4_right : Option (Grid 12) := box27020_4_gram4_rightRows.map Grid.ofRows
private theorem box27020_4_gram4_right_eq : splitChild? row27020Orientation.signs box27020_4_gram4_run0 0 0 3 7 (59454850430669) true = box27020_4_gram4_right := by decide +kernel

private def box27020_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_4_gram5_run0 : Option (Grid 12) := box27020_4_gram5_run0Rows.map Grid.ofRows
private theorem box27020_4_gram5_run0_eq : (box27020_4_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_4_gram5_run0 := by decide +kernel

private theorem box27020_4_gram5_run : box27020_4_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_4_gram5_run0 :=
  box27020_4_gram5_run0_eq

private def box27020_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram5_run0 0 0 1 7 (-88403710223975) false).map Grid.toRows)
private def box27020_4_gram5_left : Option (Grid 12) := box27020_4_gram5_leftRows.map Grid.ofRows
private theorem box27020_4_gram5_left_eq : splitChild? row27020Orientation.signs box27020_4_gram5_run0 0 0 1 7 (-88403710223975) false = box27020_4_gram5_left := by decide +kernel

private def box27020_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram5_run0 0 0 1 7 (-88403710223975) true).map Grid.toRows)
private def box27020_4_gram5_right : Option (Grid 12) := box27020_4_gram5_rightRows.map Grid.ofRows
private theorem box27020_4_gram5_right_eq : splitChild? row27020Orientation.signs box27020_4_gram5_run0 0 0 1 7 (-88403710223975) true = box27020_4_gram5_right := by decide +kernel

private def box27020_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram5_left.bind (run row27020Orientation.signs 9 0x96a7b18792a6a286a7815471827197417431))).map Grid.toRows)
private def box27020_4_gram6_run0 : Option (Grid 12) := box27020_4_gram6_run0Rows.map Grid.ofRows
private theorem box27020_4_gram6_run0_eq : (box27020_4_gram5_left.bind (run row27020Orientation.signs 9 0x96a7b18792a6a286a7815471827197417431)) = box27020_4_gram6_run0 := by decide +kernel

private theorem box27020_4_gram6_run : box27020_4_gram5_left.bind (run row27020Orientation.signs 9 0x96a7b18792a6a286a7815471827197417431) = box27020_4_gram6_run0 :=
  box27020_4_gram6_run0_eq

private def box27020_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram6_run0 0 0 3 7 (38679895179289) false).map Grid.toRows)
private def box27020_4_gram6_left : Option (Grid 12) := box27020_4_gram6_leftRows.map Grid.ofRows
private theorem box27020_4_gram6_left_eq : splitChild? row27020Orientation.signs box27020_4_gram6_run0 0 0 3 7 (38679895179289) false = box27020_4_gram6_left := by decide +kernel

private def box27020_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram6_run0 0 0 3 7 (38679895179289) true).map Grid.toRows)
private def box27020_4_gram6_right : Option (Grid 12) := box27020_4_gram6_rightRows.map Grid.ofRows
private theorem box27020_4_gram6_right_eq : splitChild? row27020Orientation.signs box27020_4_gram6_run0 0 0 3 7 (38679895179289) true = box27020_4_gram6_right := by decide +kernel

private def box27020_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b453b2539352b471b371934153413270b597b38792a6a286b174915482739753547174317031))).map Grid.toRows)
private def box27020_4_gram7_run0 : Option (Grid 12) := box27020_4_gram7_run0Rows.map Grid.ofRows
private theorem box27020_4_gram7_run0_eq : (box27020_4_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b453b2539352b471b371934153413270b597b38792a6a286b174915482739753547174317031)) = box27020_4_gram7_run0 := by decide +kernel

private theorem box27020_4_gram7_run : box27020_4_gram6_left.bind (run row27020Orientation.signs 21 0x32b7b394b453b2539352b471b371934153413270b597b38792a6a286b174915482739753547174317031) = box27020_4_gram7_run0 :=
  box27020_4_gram7_run0_eq

def box27020_4_gram7 : Tree 12 := .close 21 0x32b7b394b453b2539352b471b371934153413270b597b38792a6a286b174915482739753547174317031
private theorem box27020_4_gram7_checked : box27020_4_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram7_run (by decide +kernel)

private def box27020_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram6_right.bind (run row27020Orientation.signs 32 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352b05193415041b45092b6b394b1749174b5734273b253b072b35293525491b281b471b371b051974193413270b597b1749174827381739753b471537174317031))).map Grid.toRows)
private def box27020_4_gram8_run0 : Option (Grid 12) := box27020_4_gram8_run0Rows.map Grid.ofRows
private theorem box27020_4_gram8_run0_eq : (box27020_4_gram6_right.bind (run row27020Orientation.signs 32 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352b05193415041b45092b6b394b1749174b5734273b253b072b35293525491b281b471b371b051974193413270b597b1749174827381739753b471537174317031)) = box27020_4_gram8_run0 := by decide +kernel

private def box27020_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram8_run0.bind (run row27020Orientation.signs 21 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352))).map Grid.toRows)
private def box27020_4_gram8_run32 : Option (Grid 12) := box27020_4_gram8_run32Rows.map Grid.ofRows
private theorem box27020_4_gram8_run32_eq : (box27020_4_gram8_run0.bind (run row27020Orientation.signs 21 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352)) = box27020_4_gram8_run32 := by decide +kernel

private theorem box27020_4_gram8_run : box27020_4_gram6_right.bind (run row27020Orientation.signs 53 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352b05193415041b45092b6b394b1749174b5734273b253b072b35293525491b281b471b371b051974193413270b597b1749174827381739753b471537174317031) = box27020_4_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 21 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352b05193415041b45092b6b394b1749174b5734273b253b072b35293525491b281b471b371b051974193413270b597b1749174827381739753b471537174317031 box27020_4_gram8_run0_eq (box27020_4_gram8_run32_eq)

def box27020_4_gram8 : Tree 12 := .close 53 0xb043b472b372b0727032b2713271b2514231b031b370b540b130213042b732b732b5b394b054b2539352b05193415041b45092b6b394b1749174b5734273b253b072b35293525491b281b471b371b051974193413270b597b1749174827381739753b471537174317031
private theorem box27020_4_gram8_checked : box27020_4_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram8_run (by decide +kernel)

def box27020_4_gram6 : Tree 12 := .split 9 0x96a7b18792a6a286a7815471827197417431 3 7 (38679895179289) box27020_4_gram7 box27020_4_gram8
private theorem box27020_4_gram6_checked : box27020_4_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_4_gram6_run box27020_4_gram6_left_eq box27020_4_gram6_right_eq box27020_4_gram7_checked box27020_4_gram8_checked

private def box27020_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram5_right.bind (run row27020Orientation.signs 18 0x732032b7b3949352b281b47193415341327092b7b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_4_gram9_run0 : Option (Grid 12) := box27020_4_gram9_run0Rows.map Grid.ofRows
private theorem box27020_4_gram9_run0_eq : (box27020_4_gram5_right.bind (run row27020Orientation.signs 18 0x732032b7b3949352b281b47193415341327092b7b1749174547197517451974174317031)) = box27020_4_gram9_run0 := by decide +kernel

private theorem box27020_4_gram9_run : box27020_4_gram5_right.bind (run row27020Orientation.signs 18 0x732032b7b3949352b281b47193415341327092b7b1749174547197517451974174317031) = box27020_4_gram9_run0 :=
  box27020_4_gram9_run0_eq

def box27020_4_gram9 : Tree 12 := .close 18 0x732032b7b3949352b281b47193415341327092b7b1749174547197517451974174317031
private theorem box27020_4_gram9_checked : box27020_4_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram9_run (by decide +kernel)

def box27020_4_gram5 : Tree 12 := .split 1 0xb387 1 7 (-88403710223975) box27020_4_gram6 box27020_4_gram9
private theorem box27020_4_gram5_checked : box27020_4_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_4_gram5_run box27020_4_gram5_left_eq box27020_4_gram5_right_eq box27020_4_gram6_checked box27020_4_gram9_checked

private def box27020_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_4_gram10_run0 : Option (Grid 12) := box27020_4_gram10_run0Rows.map Grid.ofRows
private theorem box27020_4_gram10_run0_eq : (box27020_4_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_4_gram10_run0 := by decide +kernel

private theorem box27020_4_gram10_run : box27020_4_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_4_gram10_run0 :=
  box27020_4_gram10_run0_eq

private def box27020_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram10_run0 0 0 1 7 (-88403710223975) false).map Grid.toRows)
private def box27020_4_gram10_left : Option (Grid 12) := box27020_4_gram10_leftRows.map Grid.ofRows
private theorem box27020_4_gram10_left_eq : splitChild? row27020Orientation.signs box27020_4_gram10_run0 0 0 1 7 (-88403710223975) false = box27020_4_gram10_left := by decide +kernel

private def box27020_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram10_run0 0 0 1 7 (-88403710223975) true).map Grid.toRows)
private def box27020_4_gram10_right : Option (Grid 12) := box27020_4_gram10_rightRows.map Grid.ofRows
private theorem box27020_4_gram10_right_eq : splitChild? row27020Orientation.signs box27020_4_gram10_run0 0 0 1 7 (-88403710223975) true = box27020_4_gram10_right := by decide +kernel

private def box27020_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram10_left.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b25393525021213054103210b59792b6b3759753b253b3729352502121303210b5972130321092b69753b25393522130321092b6b25350412130321096a72173a7815471327174517431))).map Grid.toRows)
private def box27020_4_gram11_run0 : Option (Grid 12) := box27020_4_gram11_run0Rows.map Grid.ofRows
private theorem box27020_4_gram11_run0_eq : (box27020_4_gram10_left.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b25393525021213054103210b59792b6b3759753b253b3729352502121303210b5972130321092b69753b25393522130321092b6b25350412130321096a72173a7815471327174517431)) = box27020_4_gram11_run0 := by decide +kernel

private def box27020_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram11_run0.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b2539352502121305410))).map Grid.toRows)
private def box27020_4_gram11_run32 : Option (Grid 12) := box27020_4_gram11_run32Rows.map Grid.ofRows
private theorem box27020_4_gram11_run32_eq : (box27020_4_gram11_run0.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b2539352502121305410)) = box27020_4_gram11_run32 := by decide +kernel

private def box27020_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram11_run32.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210))).map Grid.toRows)
private def box27020_4_gram11_run64 : Option (Grid 12) := box27020_4_gram11_run64Rows.map Grid.ofRows
private theorem box27020_4_gram11_run64_eq : (box27020_4_gram11_run32.bind (run row27020Orientation.signs 32 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210)) = box27020_4_gram11_run64 := by decide +kernel

private def box27020_4_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram11_run64.bind (run row27020Orientation.signs 13 0xb597b175b394b5739753b2539143b35293529341b59792b6b495))).map Grid.toRows)
private def box27020_4_gram11_run96 : Option (Grid 12) := box27020_4_gram11_run96Rows.map Grid.ofRows
private theorem box27020_4_gram11_run96_eq : (box27020_4_gram11_run64.bind (run row27020Orientation.signs 13 0xb597b175b394b5739753b2539143b35293529341b59792b6b495)) = box27020_4_gram11_run96 := by decide +kernel

private theorem box27020_4_gram11_run : box27020_4_gram10_left.bind (run row27020Orientation.signs 109 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b25393525021213054103210b59792b6b3759753b253b3729352502121303210b5972130321092b69753b25393522130321092b6b25350412130321096a72173a7815471327174517431) = box27020_4_gram11_run96 :=
  run_from_eq row27020Orientation.signs 32 77 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b25393525021213054103210b59792b6b3759753b253b3729352502121303210b5972130321092b69753b25393522130321092b6b25350412130321096a72173a7815471327174517431 box27020_4_gram11_run0_eq (run_from_eq row27020Orientation.signs 32 45 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b2539352502121305410 box27020_4_gram11_run32_eq (run_from_eq row27020Orientation.signs 32 13 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210 box27020_4_gram11_run64_eq (box27020_4_gram11_run96_eq)))

private def box27020_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram11_run96 0 0 3 7 (80229805682048) false).map Grid.toRows)
private def box27020_4_gram11_left : Option (Grid 12) := box27020_4_gram11_leftRows.map Grid.ofRows
private theorem box27020_4_gram11_left_eq : splitChild? row27020Orientation.signs box27020_4_gram11_run96 0 0 3 7 (80229805682048) false = box27020_4_gram11_left := by decide +kernel

private def box27020_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram11_run96 0 0 3 7 (80229805682048) true).map Grid.toRows)
private def box27020_4_gram11_right : Option (Grid 12) := box27020_4_gram11_rightRows.map Grid.ofRows
private theorem box27020_4_gram11_right_eq : splitChild? row27020Orientation.signs box27020_4_gram11_run96 0 0 3 7 (80229805682048) true = box27020_4_gram11_right := by decide +kernel

private def box27020_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram11_left.bind (run row27020Orientation.signs 10 0x312032b7b394b453b3529352b471537193417431))).map Grid.toRows)
private def box27020_4_gram12_run0 : Option (Grid 12) := box27020_4_gram12_run0Rows.map Grid.ofRows
private theorem box27020_4_gram12_run0_eq : (box27020_4_gram11_left.bind (run row27020Orientation.signs 10 0x312032b7b394b453b3529352b471537193417431)) = box27020_4_gram12_run0 := by decide +kernel

private theorem box27020_4_gram12_run : box27020_4_gram11_left.bind (run row27020Orientation.signs 10 0x312032b7b394b453b3529352b471537193417431) = box27020_4_gram12_run0 :=
  box27020_4_gram12_run0_eq

def box27020_4_gram12 : Tree 12 := .close 10 0x312032b7b394b453b3529352b471537193417431
private theorem box27020_4_gram12_checked : box27020_4_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram12_run (by decide +kernel)

private def box27020_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram11_right.bind (run row27020Orientation.signs 7 0x312032b7b3949354b45354717431))).map Grid.toRows)
private def box27020_4_gram13_run0 : Option (Grid 12) := box27020_4_gram13_run0Rows.map Grid.ofRows
private theorem box27020_4_gram13_run0_eq : (box27020_4_gram11_right.bind (run row27020Orientation.signs 7 0x312032b7b3949354b45354717431)) = box27020_4_gram13_run0 := by decide +kernel

private theorem box27020_4_gram13_run : box27020_4_gram11_right.bind (run row27020Orientation.signs 7 0x312032b7b3949354b45354717431) = box27020_4_gram13_run0 :=
  box27020_4_gram13_run0_eq

def box27020_4_gram13 : Tree 12 := .close 7 0x312032b7b3949354b45354717431
private theorem box27020_4_gram13_checked : box27020_4_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram13_run (by decide +kernel)

def box27020_4_gram11 : Tree 12 := .split 109 0xb597b175b394b5739753b2539143b35293529341b59792b6b495b394b5739753b2539143b352935293413210b59792b6b394b5739753b2539143b352935293412130b59792b6b495b394b5739753b2539143b352935293413210b59792b6b495b394b5739753b2539143b35293529341213092b6b495b573b2539143b3529352934154103210b59792b6b37591549753b25393525021213054103210b59792b6b3759753b253b3729352502121303210b5972130321092b69753b25393522130321092b6b25350412130321096a72173a7815471327174517431 3 7 (80229805682048) box27020_4_gram12 box27020_4_gram13
private theorem box27020_4_gram11_checked : box27020_4_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box27020_4_gram11_run box27020_4_gram11_left_eq box27020_4_gram11_right_eq box27020_4_gram12_checked box27020_4_gram13_checked

private def box27020_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175))).map Grid.toRows)
private def box27020_4_gram14_run0 : Option (Grid 12) := box27020_4_gram14_run0Rows.map Grid.ofRows
private theorem box27020_4_gram14_run0_eq : (box27020_4_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175)) = box27020_4_gram14_run0 := by decide +kernel

private theorem box27020_4_gram14_run : box27020_4_gram10_right.bind (run row27020Orientation.signs 2 0xb253b175) = box27020_4_gram14_run0 :=
  box27020_4_gram14_run0_eq

private def box27020_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram14_run0 0 0 3 7 (80229805682048) false).map Grid.toRows)
private def box27020_4_gram14_left : Option (Grid 12) := box27020_4_gram14_leftRows.map Grid.ofRows
private theorem box27020_4_gram14_left_eq : splitChild? row27020Orientation.signs box27020_4_gram14_run0 0 0 3 7 (80229805682048) false = box27020_4_gram14_left := by decide +kernel

private def box27020_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram14_run0 0 0 3 7 (80229805682048) true).map Grid.toRows)
private def box27020_4_gram14_right : Option (Grid 12) := box27020_4_gram14_rightRows.map Grid.ofRows
private theorem box27020_4_gram14_right_eq : splitChild? row27020Orientation.signs box27020_4_gram14_run0 0 0 3 7 (80229805682048) true = box27020_4_gram14_right := by decide +kernel

private def box27020_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram14_left.bind (run row27020Orientation.signs 26 0x321032b721b732b5b394b173b453b253b3529352b371934153413270b450b38792b6b075b1749174b253b0725471537174317031))).map Grid.toRows)
private def box27020_4_gram15_run0 : Option (Grid 12) := box27020_4_gram15_run0Rows.map Grid.ofRows
private theorem box27020_4_gram15_run0_eq : (box27020_4_gram14_left.bind (run row27020Orientation.signs 26 0x321032b721b732b5b394b173b453b253b3529352b371934153413270b450b38792b6b075b1749174b253b0725471537174317031)) = box27020_4_gram15_run0 := by decide +kernel

private theorem box27020_4_gram15_run : box27020_4_gram14_left.bind (run row27020Orientation.signs 26 0x321032b721b732b5b394b173b453b253b3529352b371934153413270b450b38792b6b075b1749174b253b0725471537174317031) = box27020_4_gram15_run0 :=
  box27020_4_gram15_run0_eq

def box27020_4_gram15 : Tree 12 := .close 26 0x321032b721b732b5b394b173b453b253b3529352b371934153413270b450b38792b6b075b1749174b253b0725471537174317031
private theorem box27020_4_gram15_checked : box27020_4_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram15_run (by decide +kernel)

private def box27020_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram14_right.bind (run row27020Orientation.signs 32 0x312032b7b394b4729352b281934142312140213092b696b591743254b573827397534253b3529352549142314210321042b792b6b253b182b372b2812180b45096a7b597b375b075827381738073a7539753b0725371327174317031))).map Grid.toRows)
private def box27020_4_gram16_run0 : Option (Grid 12) := box27020_4_gram16_run0Rows.map Grid.ofRows
private theorem box27020_4_gram16_run0_eq : (box27020_4_gram14_right.bind (run row27020Orientation.signs 32 0x312032b7b394b4729352b281934142312140213092b696b591743254b573827397534253b3529352549142314210321042b792b6b253b182b372b2812180b45096a7b597b375b075827381738073a7539753b0725371327174317031)) = box27020_4_gram16_run0 := by decide +kernel

private def box27020_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram16_run0.bind (run row27020Orientation.signs 14 0x312032b7b394b4729352b281934142312140213092b696b591743254))).map Grid.toRows)
private def box27020_4_gram16_run32 : Option (Grid 12) := box27020_4_gram16_run32Rows.map Grid.ofRows
private theorem box27020_4_gram16_run32_eq : (box27020_4_gram16_run0.bind (run row27020Orientation.signs 14 0x312032b7b394b4729352b281934142312140213092b696b591743254)) = box27020_4_gram16_run32 := by decide +kernel

private theorem box27020_4_gram16_run : box27020_4_gram14_right.bind (run row27020Orientation.signs 46 0x312032b7b394b4729352b281934142312140213092b696b591743254b573827397534253b3529352549142314210321042b792b6b253b182b372b2812180b45096a7b597b375b075827381738073a7539753b0725371327174317031) = box27020_4_gram16_run32 :=
  run_from_eq row27020Orientation.signs 32 14 0x312032b7b394b4729352b281934142312140213092b696b591743254b573827397534253b3529352549142314210321042b792b6b253b182b372b2812180b45096a7b597b375b075827381738073a7539753b0725371327174317031 box27020_4_gram16_run0_eq (box27020_4_gram16_run32_eq)

def box27020_4_gram16 : Tree 12 := .close 46 0x312032b7b394b4729352b281934142312140213092b696b591743254b573827397534253b3529352549142314210321042b792b6b253b182b372b2812180b45096a7b597b375b075827381738073a7539753b0725371327174317031
private theorem box27020_4_gram16_checked : box27020_4_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram16_run (by decide +kernel)

def box27020_4_gram14 : Tree 12 := .split 2 0xb253b175 3 7 (80229805682048) box27020_4_gram15 box27020_4_gram16
private theorem box27020_4_gram14_checked : box27020_4_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram14_run box27020_4_gram14_left_eq box27020_4_gram14_right_eq box27020_4_gram15_checked box27020_4_gram16_checked

def box27020_4_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-88403710223975) box27020_4_gram11 box27020_4_gram14
private theorem box27020_4_gram10_checked : box27020_4_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram10_run box27020_4_gram10_left_eq box27020_4_gram10_right_eq box27020_4_gram11_checked box27020_4_gram14_checked

def box27020_4_gram4 : Tree 12 := .split 6 0x96a7b187b286a78182717451 3 7 (59454850430669) box27020_4_gram5 box27020_4_gram10
private theorem box27020_4_gram4_checked : box27020_4_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_4_gram4_run box27020_4_gram4_left_eq box27020_4_gram4_right_eq box27020_4_gram5_checked box27020_4_gram10_checked

private def box27020_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram3_right.bind (run row27020Orientation.signs 16 0x21507495b253705274515041b597b175b3945491937197519341b59791759751))).map Grid.toRows)
private def box27020_4_gram17_run0 : Option (Grid 12) := box27020_4_gram17_run0Rows.map Grid.ofRows
private theorem box27020_4_gram17_run0_eq : (box27020_4_gram3_right.bind (run row27020Orientation.signs 16 0x21507495b253705274515041b597b175b3945491937197519341b59791759751)) = box27020_4_gram17_run0 := by decide +kernel

private theorem box27020_4_gram17_run : box27020_4_gram3_right.bind (run row27020Orientation.signs 16 0x21507495b253705274515041b597b175b3945491937197519341b59791759751) = box27020_4_gram17_run0 :=
  box27020_4_gram17_run0_eq

private def box27020_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram17_run0 0 0 3 7 (62482016126691) false).map Grid.toRows)
private def box27020_4_gram17_left : Option (Grid 12) := box27020_4_gram17_leftRows.map Grid.ofRows
private theorem box27020_4_gram17_left_eq : splitChild? row27020Orientation.signs box27020_4_gram17_run0 0 0 3 7 (62482016126691) false = box27020_4_gram17_left := by decide +kernel

private def box27020_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram17_run0 0 0 3 7 (62482016126691) true).map Grid.toRows)
private def box27020_4_gram17_right : Option (Grid 12) := box27020_4_gram17_rightRows.map Grid.ofRows
private theorem box27020_4_gram17_right_eq : splitChild? row27020Orientation.signs box27020_4_gram17_run0 0 0 3 7 (62482016126691) true = box27020_4_gram17_right := by decide +kernel

private def box27020_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431))).map Grid.toRows)
private def box27020_4_gram18_run0 : Option (Grid 12) := box27020_4_gram18_run0Rows.map Grid.ofRows
private theorem box27020_4_gram18_run0_eq : (box27020_4_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431)) = box27020_4_gram18_run0 := by decide +kernel

private theorem box27020_4_gram18_run : box27020_4_gram17_left.bind (run row27020Orientation.signs 3 0x417371437431) = box27020_4_gram18_run0 :=
  box27020_4_gram18_run0_eq

def box27020_4_gram18 : Tree 12 := .close 3 0x417371437431
private theorem box27020_4_gram18_checked : box27020_4_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram18_run (by decide +kernel)

private def box27020_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram17_right.bind (run row27020Orientation.signs 32 0x4230321042b721b7b175b194325442535491b281827174514251b450215042b7b597b0759174b253b0725491b281975153415041b450b375b07591748273b072547174317031))).map Grid.toRows)
private def box27020_4_gram19_run0 : Option (Grid 12) := box27020_4_gram19_run0Rows.map Grid.ofRows
private theorem box27020_4_gram19_run0_eq : (box27020_4_gram17_right.bind (run row27020Orientation.signs 32 0x4230321042b721b7b175b194325442535491b281827174514251b450215042b7b597b0759174b253b0725491b281975153415041b450b375b07591748273b072547174317031)) = box27020_4_gram19_run0 := by decide +kernel

private def box27020_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram19_run0.bind (run row27020Orientation.signs 3 0x4230321042b7))).map Grid.toRows)
private def box27020_4_gram19_run32 : Option (Grid 12) := box27020_4_gram19_run32Rows.map Grid.ofRows
private theorem box27020_4_gram19_run32_eq : (box27020_4_gram19_run0.bind (run row27020Orientation.signs 3 0x4230321042b7)) = box27020_4_gram19_run32 := by decide +kernel

private theorem box27020_4_gram19_run : box27020_4_gram17_right.bind (run row27020Orientation.signs 35 0x4230321042b721b7b175b194325442535491b281827174514251b450215042b7b597b0759174b253b0725491b281975153415041b450b375b07591748273b072547174317031) = box27020_4_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 3 0x4230321042b721b7b175b194325442535491b281827174514251b450215042b7b597b0759174b253b0725491b281975153415041b450b375b07591748273b072547174317031 box27020_4_gram19_run0_eq (box27020_4_gram19_run32_eq)

def box27020_4_gram19 : Tree 12 := .close 35 0x4230321042b721b7b175b194325442535491b281827174514251b450215042b7b597b0759174b253b0725491b281975153415041b450b375b07591748273b072547174317031
private theorem box27020_4_gram19_checked : box27020_4_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram19_run (by decide +kernel)

def box27020_4_gram17 : Tree 12 := .split 16 0x21507495b253705274515041b597b175b3945491937197519341b59791759751 3 7 (62482016126691) box27020_4_gram18 box27020_4_gram19
private theorem box27020_4_gram17_checked : box27020_4_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram17_run box27020_4_gram17_left_eq box27020_4_gram17_right_eq box27020_4_gram18_checked box27020_4_gram19_checked

def box27020_4_gram3 : Tree 12 := .split 1 0xb387 1 7 (-64957439734134) box27020_4_gram4 box27020_4_gram17
private theorem box27020_4_gram3_checked : box27020_4_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_4_gram3_run box27020_4_gram3_left_eq box27020_4_gram3_right_eq box27020_4_gram4_checked box27020_4_gram17_checked

private def box27020_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_4_gram20_run0 : Option (Grid 12) := box27020_4_gram20_run0Rows.map Grid.ofRows
private theorem box27020_4_gram20_run0_eq : (box27020_4_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_4_gram20_run0 := by decide +kernel

private theorem box27020_4_gram20_run : box27020_4_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_4_gram20_run0 :=
  box27020_4_gram20_run0_eq

private def box27020_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram20_run0 0 0 1 7 (-64957439734134) false).map Grid.toRows)
private def box27020_4_gram20_left : Option (Grid 12) := box27020_4_gram20_leftRows.map Grid.ofRows
private theorem box27020_4_gram20_left_eq : splitChild? row27020Orientation.signs box27020_4_gram20_run0 0 0 1 7 (-64957439734134) false = box27020_4_gram20_left := by decide +kernel

private def box27020_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram20_run0 0 0 1 7 (-64957439734134) true).map Grid.toRows)
private def box27020_4_gram20_right : Option (Grid 12) := box27020_4_gram20_rightRows.map Grid.ofRows
private theorem box27020_4_gram20_right_eq : splitChild? row27020Orientation.signs box27020_4_gram20_run0 0 0 1 7 (-64957439734134) true = box27020_4_gram20_right := by decide +kernel

private def box27020_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271))).map Grid.toRows)
private def box27020_4_gram21_run0 : Option (Grid 12) := box27020_4_gram21_run0Rows.map Grid.ofRows
private theorem box27020_4_gram21_run0_eq : (box27020_4_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271)) = box27020_4_gram21_run0 := by decide +kernel

private theorem box27020_4_gram21_run : box27020_4_gram20_left.bind (run row27020Orientation.signs 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271) = box27020_4_gram21_run0 :=
  box27020_4_gram21_run0_eq

def box27020_4_gram21 : Tree 12 := .close 20 0x31949352915221303210328792b682b6b253b372b281827173215321213032102130b187b1753271
private theorem box27020_4_gram21_checked : box27020_4_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram21_run (by decide +kernel)

private def box27020_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram20_right.bind (run row27020Orientation.signs 10 0x321021505021b375b1755041b597549197519175))).map Grid.toRows)
private def box27020_4_gram22_run0 : Option (Grid 12) := box27020_4_gram22_run0Rows.map Grid.ofRows
private theorem box27020_4_gram22_run0_eq : (box27020_4_gram20_right.bind (run row27020Orientation.signs 10 0x321021505021b375b1755041b597549197519175)) = box27020_4_gram22_run0 := by decide +kernel

private theorem box27020_4_gram22_run : box27020_4_gram20_right.bind (run row27020Orientation.signs 10 0x321021505021b375b1755041b597549197519175) = box27020_4_gram22_run0 :=
  box27020_4_gram22_run0_eq

private def box27020_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram22_run0 0 0 3 7 (142544186679690) false).map Grid.toRows)
private def box27020_4_gram22_left : Option (Grid 12) := box27020_4_gram22_leftRows.map Grid.ofRows
private theorem box27020_4_gram22_left_eq : splitChild? row27020Orientation.signs box27020_4_gram22_run0 0 0 3 7 (142544186679690) false = box27020_4_gram22_left := by decide +kernel

private def box27020_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_4_gram22_run0 0 0 3 7 (142544186679690) true).map Grid.toRows)
private def box27020_4_gram22_right : Option (Grid 12) := box27020_4_gram22_rightRows.map Grid.ofRows
private theorem box27020_4_gram22_right_eq : splitChild? row27020Orientation.signs box27020_4_gram22_run0 0 0 3 7 (142544186679690) true = box27020_4_gram22_right := by decide +kernel

private def box27020_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram22_left.bind (run row27020Orientation.signs 21 0x321021b7328782b6b175b182b28182712130b597328782b69753b253b372935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_4_gram23_run0 : Option (Grid 12) := box27020_4_gram23_run0Rows.map Grid.ofRows
private theorem box27020_4_gram23_run0_eq : (box27020_4_gram22_left.bind (run row27020Orientation.signs 21 0x321021b7328782b6b175b182b28182712130b597328782b69753b253b372935292b6b253b372b2818273)) = box27020_4_gram23_run0 := by decide +kernel

private theorem box27020_4_gram23_run : box27020_4_gram22_left.bind (run row27020Orientation.signs 21 0x321021b7328782b6b175b182b28182712130b597328782b69753b253b372935292b6b253b372b2818273) = box27020_4_gram23_run0 :=
  box27020_4_gram23_run0_eq

def box27020_4_gram23 : Tree 12 := .close 21 0x321021b7328782b6b175b182b28182712130b597328782b69753b253b372935292b6b253b372b2818273
private theorem box27020_4_gram23_checked : box27020_4_gram23.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27020_4_gram23_run (by decide +kernel)

private def box27020_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_4_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275))).map Grid.toRows)
private def box27020_4_gram24_run0 : Option (Grid 12) := box27020_4_gram24_run0Rows.map Grid.ofRows
private theorem box27020_4_gram24_run0_eq : (box27020_4_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275)) = box27020_4_gram24_run0 := by decide +kernel

private theorem box27020_4_gram24_run : box27020_4_gram22_right.bind (run row27020Orientation.signs 6 0xb86282b1b281827121303275) = box27020_4_gram24_run0 :=
  box27020_4_gram24_run0_eq

def box27020_4_gram24 : Tree 12 := .close 6 0xb86282b1b281827121303275
private theorem box27020_4_gram24_checked : box27020_4_gram24.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27020_4_gram24_run (by decide +kernel)

def box27020_4_gram22 : Tree 12 := .split 10 0x321021505021b375b1755041b597549197519175 3 7 (142544186679690) box27020_4_gram23 box27020_4_gram24
private theorem box27020_4_gram22_checked : box27020_4_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram22_run box27020_4_gram22_left_eq box27020_4_gram22_right_eq box27020_4_gram23_checked box27020_4_gram24_checked

def box27020_4_gram20 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-64957439734134) box27020_4_gram21 box27020_4_gram22
private theorem box27020_4_gram20_checked : box27020_4_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram20_run box27020_4_gram20_left_eq box27020_4_gram20_right_eq box27020_4_gram21_checked box27020_4_gram22_checked

def box27020_4_gram2 : Tree 12 := .split 1 0x3210 3 7 (101004760933428) box27020_4_gram3 box27020_4_gram20
private theorem box27020_4_gram2_checked : box27020_4_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_4_gram2_run box27020_4_gram2_left_eq box27020_4_gram2_right_eq box27020_4_gram3_checked box27020_4_gram20_checked

def box27020_4_gram0 : Tree 12 := .split 22 0x93412150b495915450415021215054105491504150212150915498a15491b195927591545043a15261525491 1 7 (-111849980713815) box27020_4_gram1 box27020_4_gram2
private theorem box27020_4_gram0_checked : box27020_4_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_4_start = true :=
  Tree.checkToFrom_split_eq box27020_4_gram0_run box27020_4_gram0_left_eq box27020_4_gram0_right_eq box27020_4_gram1_checked box27020_4_gram2_checked

def box27020_4 : CoherenceTree 12 := .box box27020_4_gram0

theorem box27020_4_checked : box27020_4.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27020_4_gram0)
    box27020_4_start_eq box27020_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
