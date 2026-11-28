module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18976_7_start : Option (Grid 12) := box18976_7_startRows.map Grid.ofRows
private theorem box18976_7_start_eq : (some (angleStart row18976Pattern row18976Cuts (206373934487043, 206743370393976))) = box18976_7_start := by decide +kernel

private def box18976_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_start.bind (run row18976Orientation.signs 16 0x6152653221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18976_7_gram0_run0 : Option (Grid 12) := box18976_7_gram0_run0Rows.map Grid.ofRows
private theorem box18976_7_gram0_run0_eq : (box18976_7_start.bind (run row18976Orientation.signs 16 0x6152653221303210215321303210215321303210215321303210215321303210)) = box18976_7_gram0_run0 := by decide +kernel

private theorem box18976_7_gram0_run : box18976_7_start.bind (run row18976Orientation.signs 16 0x6152653221303210215321303210215321303210215321303210215321303210) = box18976_7_gram0_run0 :=
  box18976_7_gram0_run0_eq

private def box18976_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram0_run0 0 0 4 5 (116139792878994) false).map Grid.toRows)
private def box18976_7_gram0_left : Option (Grid 12) := box18976_7_gram0_leftRows.map Grid.ofRows
private theorem box18976_7_gram0_left_eq : splitChild? row18976Orientation.signs box18976_7_gram0_run0 0 0 4 5 (116139792878994) false = box18976_7_gram0_left := by decide +kernel

private def box18976_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram0_run0 0 0 4 5 (116139792878994) true).map Grid.toRows)
private def box18976_7_gram0_right : Option (Grid 12) := box18976_7_gram0_rightRows.map Grid.ofRows
private theorem box18976_7_gram0_right_eq : splitChild? row18976Orientation.signs box18976_7_gram0_run0 0 0 4 5 (116139792878994) true = box18976_7_gram0_right := by decide +kernel

private def box18976_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram0_left.bind (run row18976Orientation.signs 3 0x603243514251))).map Grid.toRows)
private def box18976_7_gram1_run0 : Option (Grid 12) := box18976_7_gram1_run0Rows.map Grid.ofRows
private theorem box18976_7_gram1_run0_eq : (box18976_7_gram0_left.bind (run row18976Orientation.signs 3 0x603243514251)) = box18976_7_gram1_run0 := by decide +kernel

private theorem box18976_7_gram1_run : box18976_7_gram0_left.bind (run row18976Orientation.signs 3 0x603243514251) = box18976_7_gram1_run0 :=
  box18976_7_gram1_run0_eq

private def box18976_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram1_run0 0 0 3 4 (141598079977883) false).map Grid.toRows)
private def box18976_7_gram1_left : Option (Grid 12) := box18976_7_gram1_leftRows.map Grid.ofRows
private theorem box18976_7_gram1_left_eq : splitChild? row18976Orientation.signs box18976_7_gram1_run0 0 0 3 4 (141598079977883) false = box18976_7_gram1_left := by decide +kernel

private def box18976_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram1_run0 0 0 3 4 (141598079977883) true).map Grid.toRows)
private def box18976_7_gram1_right : Option (Grid 12) := box18976_7_gram1_rightRows.map Grid.ofRows
private theorem box18976_7_gram1_right_eq : splitChild? row18976Orientation.signs box18976_7_gram1_run0 0 0 3 4 (141598079977883) true = box18976_7_gram1_right := by decide +kernel

private def box18976_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram1_left.bind (run row18976Orientation.signs 32 0x6042603242314031426021303210436560845364635454634263216364536543653260324031213032104286436582656184635454632163645365322130321061846354546364532153814365322130321043658563546364538153215365325341))).map Grid.toRows)
private def box18976_7_gram2_run0 : Option (Grid 12) := box18976_7_gram2_run0Rows.map Grid.ofRows
private theorem box18976_7_gram2_run0_eq : (box18976_7_gram1_left.bind (run row18976Orientation.signs 32 0x6042603242314031426021303210436560845364635454634263216364536543653260324031213032104286436582656184635454632163645365322130321061846354546364532153814365322130321043658563546364538153215365325341)) = box18976_7_gram2_run0 := by decide +kernel

private def box18976_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram2_run0.bind (run row18976Orientation.signs 17 0x60426032423140314260213032104365608453646354546342632163645365436532))).map Grid.toRows)
private def box18976_7_gram2_run32 : Option (Grid 12) := box18976_7_gram2_run32Rows.map Grid.ofRows
private theorem box18976_7_gram2_run32_eq : (box18976_7_gram2_run0.bind (run row18976Orientation.signs 17 0x60426032423140314260213032104365608453646354546342632163645365436532)) = box18976_7_gram2_run32 := by decide +kernel

private theorem box18976_7_gram2_run : box18976_7_gram1_left.bind (run row18976Orientation.signs 49 0x6042603242314031426021303210436560845364635454634263216364536543653260324031213032104286436582656184635454632163645365322130321061846354546364532153814365322130321043658563546364538153215365325341) = box18976_7_gram2_run32 :=
  run_from_eq row18976Orientation.signs 32 17 0x6042603242314031426021303210436560845364635454634263216364536543653260324031213032104286436582656184635454632163645365322130321061846354546364532153814365322130321043658563546364538153215365325341 box18976_7_gram2_run0_eq (box18976_7_gram2_run32_eq)

def box18976_7_gram2 : Tree 12 := .close 49 0x6042603242314031426021303210436560845364635454634263216364536543653260324031213032104286436582656184635454632163645365322130321061846354546364532153814365322130321043658563546364538153215365325341
private theorem box18976_7_gram2_checked : box18976_7_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_7_gram2_run (by decide +kernel)

private def box18976_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram1_right.bind (run row18976Orientation.signs 3 0x814064538143))).map Grid.toRows)
private def box18976_7_gram3_run0 : Option (Grid 12) := box18976_7_gram3_run0Rows.map Grid.ofRows
private theorem box18976_7_gram3_run0_eq : (box18976_7_gram1_right.bind (run row18976Orientation.signs 3 0x814064538143)) = box18976_7_gram3_run0 := by decide +kernel

private theorem box18976_7_gram3_run : box18976_7_gram1_right.bind (run row18976Orientation.signs 3 0x814064538143) = box18976_7_gram3_run0 :=
  box18976_7_gram3_run0_eq

private def box18976_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram3_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box18976_7_gram3_left : Option (Grid 12) := box18976_7_gram3_leftRows.map Grid.ofRows
private theorem box18976_7_gram3_left_eq : splitChild? row18976Orientation.signs box18976_7_gram3_run0 0 0 4 5 (70838004121503) false = box18976_7_gram3_left := by decide +kernel

private def box18976_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram3_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box18976_7_gram3_right : Option (Grid 12) := box18976_7_gram3_rightRows.map Grid.ofRows
private theorem box18976_7_gram3_right_eq : splitChild? row18976Orientation.signs box18976_7_gram3_run0 0 0 4 5 (70838004121503) true = box18976_7_gram3_right := by decide +kernel

private theorem box18976_7_gram4_run : box18976_7_gram3_left.bind (run row18976Orientation.signs 0 0x0) = box18976_7_gram3_left :=
  run_from_zero row18976Orientation.signs 0 box18976_7_gram3_left

private def box18976_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram3_left 0 0 3 4 (174170725185929) false).map Grid.toRows)
private def box18976_7_gram4_left : Option (Grid 12) := box18976_7_gram4_leftRows.map Grid.ofRows
private theorem box18976_7_gram4_left_eq : splitChild? row18976Orientation.signs box18976_7_gram3_left 0 0 3 4 (174170725185929) false = box18976_7_gram4_left := by decide +kernel

private def box18976_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram3_left 0 0 3 4 (174170725185929) true).map Grid.toRows)
private def box18976_7_gram4_right : Option (Grid 12) := box18976_7_gram4_rightRows.map Grid.ofRows
private theorem box18976_7_gram4_right_eq : splitChild? row18976Orientation.signs box18976_7_gram3_left 0 0 3 4 (174170725185929) true = box18976_7_gram4_right := by decide +kernel

private def box18976_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram4_left.bind (run row18976Orientation.signs 12 0x634161306184608463545463645381436532534154314031))).map Grid.toRows)
private def box18976_7_gram5_run0 : Option (Grid 12) := box18976_7_gram5_run0Rows.map Grid.ofRows
private theorem box18976_7_gram5_run0_eq : (box18976_7_gram4_left.bind (run row18976Orientation.signs 12 0x634161306184608463545463645381436532534154314031)) = box18976_7_gram5_run0 := by decide +kernel

private theorem box18976_7_gram5_run : box18976_7_gram4_left.bind (run row18976Orientation.signs 12 0x634161306184608463545463645381436532534154314031) = box18976_7_gram5_run0 :=
  box18976_7_gram5_run0_eq

def box18976_7_gram5 : Tree 12 := .close 12 0x634161306184608463545463645381436532534154314031
private theorem box18976_7_gram5_checked : box18976_7_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box18976_7_gram5_run (by decide +kernel)

private def box18976_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram4_right.bind (run row18976Orientation.signs 18 0x418381636132632121303210618481632163613221303210618421638140618481434031))).map Grid.toRows)
private def box18976_7_gram6_run0 : Option (Grid 12) := box18976_7_gram6_run0Rows.map Grid.ofRows
private theorem box18976_7_gram6_run0_eq : (box18976_7_gram4_right.bind (run row18976Orientation.signs 18 0x418381636132632121303210618481632163613221303210618421638140618481434031)) = box18976_7_gram6_run0 := by decide +kernel

private theorem box18976_7_gram6_run : box18976_7_gram4_right.bind (run row18976Orientation.signs 18 0x418381636132632121303210618481632163613221303210618421638140618481434031) = box18976_7_gram6_run0 :=
  box18976_7_gram6_run0_eq

def box18976_7_gram6 : Tree 12 := .close 18 0x418381636132632121303210618481632163613221303210618421638140618481434031
private theorem box18976_7_gram6_checked : box18976_7_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_7_gram6_run (by decide +kernel)

def box18976_7_gram4 : Tree 12 := .split 0 0x0 3 4 (174170725185929) box18976_7_gram5 box18976_7_gram6
private theorem box18976_7_gram4_checked : box18976_7_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box18976_7_gram4_run box18976_7_gram4_left_eq box18976_7_gram4_right_eq box18976_7_gram5_checked box18976_7_gram6_checked

private def box18976_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram3_right.bind (run row18976Orientation.signs 15 0x215321303210618481636132643121303210618421536132321021535341))).map Grid.toRows)
private def box18976_7_gram7_run0 : Option (Grid 12) := box18976_7_gram7_run0Rows.map Grid.ofRows
private theorem box18976_7_gram7_run0_eq : (box18976_7_gram3_right.bind (run row18976Orientation.signs 15 0x215321303210618481636132643121303210618421536132321021535341)) = box18976_7_gram7_run0 := by decide +kernel

private theorem box18976_7_gram7_run : box18976_7_gram3_right.bind (run row18976Orientation.signs 15 0x215321303210618481636132643121303210618421536132321021535341) = box18976_7_gram7_run0 :=
  box18976_7_gram7_run0_eq

private def box18976_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram7_run0 0 0 3 4 (174170725185929) false).map Grid.toRows)
private def box18976_7_gram7_left : Option (Grid 12) := box18976_7_gram7_leftRows.map Grid.ofRows
private theorem box18976_7_gram7_left_eq : splitChild? row18976Orientation.signs box18976_7_gram7_run0 0 0 3 4 (174170725185929) false = box18976_7_gram7_left := by decide +kernel

private def box18976_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram7_run0 0 0 3 4 (174170725185929) true).map Grid.toRows)
private def box18976_7_gram7_right : Option (Grid 12) := box18976_7_gram7_rightRows.map Grid.ofRows
private theorem box18976_7_gram7_right_eq : splitChild? row18976Orientation.signs box18976_7_gram7_run0 0 0 3 4 (174170725185929) true = box18976_7_gram7_right := by decide +kernel

private def box18976_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram7_left.bind (run row18976Orientation.signs 21 0x321032644263216342533261643142312130632032106184608421538143613253416431403121303210))).map Grid.toRows)
private def box18976_7_gram8_run0 : Option (Grid 12) := box18976_7_gram8_run0Rows.map Grid.ofRows
private theorem box18976_7_gram8_run0_eq : (box18976_7_gram7_left.bind (run row18976Orientation.signs 21 0x321032644263216342533261643142312130632032106184608421538143613253416431403121303210)) = box18976_7_gram8_run0 := by decide +kernel

private theorem box18976_7_gram8_run : box18976_7_gram7_left.bind (run row18976Orientation.signs 21 0x321032644263216342533261643142312130632032106184608421538143613253416431403121303210) = box18976_7_gram8_run0 :=
  box18976_7_gram8_run0_eq

def box18976_7_gram8 : Tree 12 := .close 21 0x321032644263216342533261643142312130632032106184608421538143613253416431403121303210
private theorem box18976_7_gram8_checked : box18976_7_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box18976_7_gram8_run (by decide +kernel)

private def box18976_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram7_right.bind (run row18976Orientation.signs 14 0x61848163613263212150213032106184215381435341504140315021))).map Grid.toRows)
private def box18976_7_gram9_run0 : Option (Grid 12) := box18976_7_gram9_run0Rows.map Grid.ofRows
private theorem box18976_7_gram9_run0_eq : (box18976_7_gram7_right.bind (run row18976Orientation.signs 14 0x61848163613263212150213032106184215381435341504140315021)) = box18976_7_gram9_run0 := by decide +kernel

private theorem box18976_7_gram9_run : box18976_7_gram7_right.bind (run row18976Orientation.signs 14 0x61848163613263212150213032106184215381435341504140315021) = box18976_7_gram9_run0 :=
  box18976_7_gram9_run0_eq

def box18976_7_gram9 : Tree 12 := .close 14 0x61848163613263212150213032106184215381435341504140315021
private theorem box18976_7_gram9_checked : box18976_7_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box18976_7_gram9_run (by decide +kernel)

def box18976_7_gram7 : Tree 12 := .split 15 0x215321303210618481636132643121303210618421536132321021535341 3 4 (174170725185929) box18976_7_gram8 box18976_7_gram9
private theorem box18976_7_gram7_checked : box18976_7_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box18976_7_gram7_run box18976_7_gram7_left_eq box18976_7_gram7_right_eq box18976_7_gram8_checked box18976_7_gram9_checked

def box18976_7_gram3 : Tree 12 := .split 3 0x814064538143 4 5 (70838004121503) box18976_7_gram4 box18976_7_gram7
private theorem box18976_7_gram3_checked : box18976_7_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_7_gram3_run box18976_7_gram3_left_eq box18976_7_gram3_right_eq box18976_7_gram4_checked box18976_7_gram7_checked

def box18976_7_gram1 : Tree 12 := .split 3 0x603243514251 3 4 (141598079977883) box18976_7_gram2 box18976_7_gram3
private theorem box18976_7_gram1_checked : box18976_7_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_7_gram1_run box18976_7_gram1_left_eq box18976_7_gram1_right_eq box18976_7_gram2_checked box18976_7_gram3_checked

private def box18976_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram0_right.bind (run row18976Orientation.signs 21 0xb052502121303210b2542153613242312130321042532153213032102153213032104385215342103210))).map Grid.toRows)
private def box18976_7_gram10_run0 : Option (Grid 12) := box18976_7_gram10_run0Rows.map Grid.ofRows
private theorem box18976_7_gram10_run0_eq : (box18976_7_gram0_right.bind (run row18976Orientation.signs 21 0xb052502121303210b2542153613242312130321042532153213032102153213032104385215342103210)) = box18976_7_gram10_run0 := by decide +kernel

private theorem box18976_7_gram10_run : box18976_7_gram0_right.bind (run row18976Orientation.signs 21 0xb052502121303210b2542153613242312130321042532153213032102153213032104385215342103210) = box18976_7_gram10_run0 :=
  box18976_7_gram10_run0_eq

private def box18976_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram10_run0 0 0 3 4 (141398287270644) false).map Grid.toRows)
private def box18976_7_gram10_left : Option (Grid 12) := box18976_7_gram10_leftRows.map Grid.ofRows
private theorem box18976_7_gram10_left_eq : splitChild? row18976Orientation.signs box18976_7_gram10_run0 0 0 3 4 (141398287270644) false = box18976_7_gram10_left := by decide +kernel

private def box18976_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram10_run0 0 0 3 4 (141398287270644) true).map Grid.toRows)
private def box18976_7_gram10_right : Option (Grid 12) := box18976_7_gram10_rightRows.map Grid.ofRows
private theorem box18976_7_gram10_right_eq : splitChild? row18976Orientation.signs box18976_7_gram10_run0 0 0 3 4 (141398287270644) true = box18976_7_gram10_right := by decide +kernel

private def box18976_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram10_left.bind (run row18976Orientation.signs 2 0x54838143))).map Grid.toRows)
private def box18976_7_gram11_run0 : Option (Grid 12) := box18976_7_gram11_run0Rows.map Grid.ofRows
private theorem box18976_7_gram11_run0_eq : (box18976_7_gram10_left.bind (run row18976Orientation.signs 2 0x54838143)) = box18976_7_gram11_run0 := by decide +kernel

private theorem box18976_7_gram11_run : box18976_7_gram10_left.bind (run row18976Orientation.signs 2 0x54838143) = box18976_7_gram11_run0 :=
  box18976_7_gram11_run0_eq

private def box18976_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram11_run0 0 0 4 5 (154614353861122) false).map Grid.toRows)
private def box18976_7_gram11_left : Option (Grid 12) := box18976_7_gram11_leftRows.map Grid.ofRows
private theorem box18976_7_gram11_left_eq : splitChild? row18976Orientation.signs box18976_7_gram11_run0 0 0 4 5 (154614353861122) false = box18976_7_gram11_left := by decide +kernel

private def box18976_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram11_run0 0 0 4 5 (154614353861122) true).map Grid.toRows)
private def box18976_7_gram11_right : Option (Grid 12) := box18976_7_gram11_rightRows.map Grid.ofRows
private theorem box18976_7_gram11_right_eq : splitChild? row18976Orientation.signs box18976_7_gram11_run0 0 0 4 5 (154614353861122) true = box18976_7_gram11_right := by decide +kernel

private def box18976_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram11_left.bind (run row18976Orientation.signs 2 0x61846453))).map Grid.toRows)
private def box18976_7_gram12_run0 : Option (Grid 12) := box18976_7_gram12_run0Rows.map Grid.ofRows
private theorem box18976_7_gram12_run0_eq : (box18976_7_gram11_left.bind (run row18976Orientation.signs 2 0x61846453)) = box18976_7_gram12_run0 := by decide +kernel

private theorem box18976_7_gram12_run : box18976_7_gram11_left.bind (run row18976Orientation.signs 2 0x61846453) = box18976_7_gram12_run0 :=
  box18976_7_gram12_run0_eq

private def box18976_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram12_run0 0 0 3 4 (108725745708978) false).map Grid.toRows)
private def box18976_7_gram12_left : Option (Grid 12) := box18976_7_gram12_leftRows.map Grid.ofRows
private theorem box18976_7_gram12_left_eq : splitChild? row18976Orientation.signs box18976_7_gram12_run0 0 0 3 4 (108725745708978) false = box18976_7_gram12_left := by decide +kernel

private def box18976_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_7_gram12_run0 0 0 3 4 (108725745708978) true).map Grid.toRows)
private def box18976_7_gram12_right : Option (Grid 12) := box18976_7_gram12_rightRows.map Grid.ofRows
private theorem box18976_7_gram12_right_eq : splitChild? row18976Orientation.signs box18976_7_gram12_run0 0 0 3 4 (108725745708978) true = box18976_7_gram12_right := by decide +kernel

private def box18976_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram12_left.bind (run row18976Orientation.signs 32 0x63a9a3b793549563ba539342a632b3403240a3b792a6638593544263ba536453b043b342b042a6326532854153414231403132404385426364538143b341934153414031))).map Grid.toRows)
private def box18976_7_gram13_run0 : Option (Grid 12) := box18976_7_gram13_run0Rows.map Grid.ofRows
private theorem box18976_7_gram13_run0_eq : (box18976_7_gram12_left.bind (run row18976Orientation.signs 32 0x63a9a3b793549563ba539342a632b3403240a3b792a6638593544263ba536453b043b342b042a6326532854153414231403132404385426364538143b341934153414031)) = box18976_7_gram13_run0 := by decide +kernel

private def box18976_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram13_run0.bind (run row18976Orientation.signs 2 0x63a9a3b7))).map Grid.toRows)
private def box18976_7_gram13_run32 : Option (Grid 12) := box18976_7_gram13_run32Rows.map Grid.ofRows
private theorem box18976_7_gram13_run32_eq : (box18976_7_gram13_run0.bind (run row18976Orientation.signs 2 0x63a9a3b7)) = box18976_7_gram13_run32 := by decide +kernel

private theorem box18976_7_gram13_run : box18976_7_gram12_left.bind (run row18976Orientation.signs 34 0x63a9a3b793549563ba539342a632b3403240a3b792a6638593544263ba536453b043b342b042a6326532854153414231403132404385426364538143b341934153414031) = box18976_7_gram13_run32 :=
  run_from_eq row18976Orientation.signs 32 2 0x63a9a3b793549563ba539342a632b3403240a3b792a6638593544263ba536453b043b342b042a6326532854153414231403132404385426364538143b341934153414031 box18976_7_gram13_run0_eq (box18976_7_gram13_run32_eq)

def box18976_7_gram13 : Tree 12 := .close 34 0x63a9a3b793549563ba539342a632b3403240a3b792a6638593544263ba536453b043b342b042a6326532854153414231403132404385426364538143b341934153414031
private theorem box18976_7_gram13_checked : box18976_7_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box18976_7_gram13_run (by decide +kernel)

private def box18976_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram12_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031))).map Grid.toRows)
private def box18976_7_gram14_run0 : Option (Grid 12) := box18976_7_gram14_run0Rows.map Grid.ofRows
private theorem box18976_7_gram14_run0_eq : (box18976_7_gram12_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031)) = box18976_7_gram14_run0 := by decide +kernel

private theorem box18976_7_gram14_run : box18976_7_gram12_right.bind (run row18976Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031) = box18976_7_gram14_run0 :=
  box18976_7_gram14_run0_eq

def box18976_7_gram14 : Tree 12 := .close 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031
private theorem box18976_7_gram14_checked : box18976_7_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_7_gram14_run (by decide +kernel)

def box18976_7_gram12 : Tree 12 := .split 2 0x61846453 3 4 (108725745708978) box18976_7_gram13 box18976_7_gram14
private theorem box18976_7_gram12_checked : box18976_7_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box18976_7_gram12_run box18976_7_gram12_left_eq box18976_7_gram12_right_eq box18976_7_gram13_checked box18976_7_gram14_checked

private def box18976_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram11_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341))).map Grid.toRows)
private def box18976_7_gram15_run0 : Option (Grid 12) := box18976_7_gram15_run0Rows.map Grid.ofRows
private theorem box18976_7_gram15_run0_eq : (box18976_7_gram11_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341)) = box18976_7_gram15_run0 := by decide +kernel

private theorem box18976_7_gram15_run : box18976_7_gram11_right.bind (run row18976Orientation.signs 9 0x43212130321042b54385b254548321535341) = box18976_7_gram15_run0 :=
  box18976_7_gram15_run0_eq

def box18976_7_gram15 : Tree 12 := .close 9 0x43212130321042b54385b254548321535341
private theorem box18976_7_gram15_checked : box18976_7_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box18976_7_gram15_run (by decide +kernel)

def box18976_7_gram11 : Tree 12 := .split 2 0x54838143 4 5 (154614353861122) box18976_7_gram12 box18976_7_gram15
private theorem box18976_7_gram11_checked : box18976_7_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box18976_7_gram11_run box18976_7_gram11_left_eq box18976_7_gram11_right_eq box18976_7_gram12_checked box18976_7_gram15_checked

private def box18976_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_7_gram10_right.bind (run row18976Orientation.signs 22 0x4321213032104253215343525342543253414231213043103210425321535432405153414253543242314031))).map Grid.toRows)
private def box18976_7_gram16_run0 : Option (Grid 12) := box18976_7_gram16_run0Rows.map Grid.ofRows
private theorem box18976_7_gram16_run0_eq : (box18976_7_gram10_right.bind (run row18976Orientation.signs 22 0x4321213032104253215343525342543253414231213043103210425321535432405153414253543242314031)) = box18976_7_gram16_run0 := by decide +kernel

private theorem box18976_7_gram16_run : box18976_7_gram10_right.bind (run row18976Orientation.signs 22 0x4321213032104253215343525342543253414231213043103210425321535432405153414253543242314031) = box18976_7_gram16_run0 :=
  box18976_7_gram16_run0_eq

def box18976_7_gram16 : Tree 12 := .close 22 0x4321213032104253215343525342543253414231213043103210425321535432405153414253543242314031
private theorem box18976_7_gram16_checked : box18976_7_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box18976_7_gram16_run (by decide +kernel)

def box18976_7_gram10 : Tree 12 := .split 21 0xb052502121303210b2542153613242312130321042532153213032102153213032104385215342103210 3 4 (141398287270644) box18976_7_gram11 box18976_7_gram16
private theorem box18976_7_gram10_checked : box18976_7_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_7_gram10_run box18976_7_gram10_left_eq box18976_7_gram10_right_eq box18976_7_gram11_checked box18976_7_gram16_checked

def box18976_7_gram0 : Tree 12 := .split 16 0x6152653221303210215321303210215321303210215321303210215321303210 4 5 (116139792878994) box18976_7_gram1 box18976_7_gram10
private theorem box18976_7_gram0_checked : box18976_7_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_7_start = true :=
  Tree.checkToFrom_split_eq box18976_7_gram0_run box18976_7_gram0_left_eq box18976_7_gram0_right_eq box18976_7_gram1_checked box18976_7_gram10_checked

def box18976_7 : CoherenceTree 12 := .box box18976_7_gram0

theorem box18976_7_checked : box18976_7.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18976_7_gram0)
    box18976_7_start_eq box18976_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
