module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30243_2_start : Option (Grid 12) := box30243_2_startRows.map Grid.ofRows
private theorem box30243_2_start_eq : (some (angleStart row30243Pattern row30243Cuts (204526754952379, 204896190859312))) = box30243_2_start := by decide +kernel

private def box30243_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_start.bind (run row30243Orientation.signs 6 0x615321536053658243813180))).map Grid.toRows)
private def box30243_2_gram0_run0 : Option (Grid 12) := box30243_2_gram0_run0Rows.map Grid.ofRows
private theorem box30243_2_gram0_run0_eq : (box30243_2_start.bind (run row30243Orientation.signs 6 0x615321536053658243813180)) = box30243_2_gram0_run0 := by decide +kernel

private theorem box30243_2_gram0_run : box30243_2_start.bind (run row30243Orientation.signs 6 0x615321536053658243813180) = box30243_2_gram0_run0 :=
  box30243_2_gram0_run0_eq

private def box30243_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_run0 0 0 3 4 (50210988201028) false).map Grid.toRows)
private def box30243_2_gram0_left : Option (Grid 12) := box30243_2_gram0_leftRows.map Grid.ofRows
private theorem box30243_2_gram0_left_eq : splitChild? row30243Orientation.signs box30243_2_gram0_run0 0 0 3 4 (50210988201028) false = box30243_2_gram0_left := by decide +kernel

private def box30243_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_run0 0 0 3 4 (50210988201028) true).map Grid.toRows)
private def box30243_2_gram0_right : Option (Grid 12) := box30243_2_gram0_rightRows.map Grid.ofRows
private theorem box30243_2_gram0_right_eq : splitChild? row30243Orientation.signs box30243_2_gram0_run0 0 0 3 4 (50210988201028) true = box30243_2_gram0_right := by decide +kernel

private theorem box30243_2_gram1_run : box30243_2_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_2_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_2_gram0_left

private def box30243_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_left 0 0 3 4 (-27131613128114) false).map Grid.toRows)
private def box30243_2_gram1_left : Option (Grid 12) := box30243_2_gram1_leftRows.map Grid.ofRows
private theorem box30243_2_gram1_left_eq : splitChild? row30243Orientation.signs box30243_2_gram0_left 0 0 3 4 (-27131613128114) false = box30243_2_gram1_left := by decide +kernel

private def box30243_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_left 0 0 3 4 (-27131613128114) true).map Grid.toRows)
private def box30243_2_gram1_right : Option (Grid 12) := box30243_2_gram1_rightRows.map Grid.ofRows
private theorem box30243_2_gram1_right_eq : splitChild? row30243Orientation.signs box30243_2_gram0_left 0 0 3 4 (-27131613128114) true = box30243_2_gram1_right := by decide +kernel

private def box30243_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram1_left.bind (run row30243Orientation.signs 7 0x3184643061a8a184548384534031))).map Grid.toRows)
private def box30243_2_gram2_run0 : Option (Grid 12) := box30243_2_gram2_run0Rows.map Grid.ofRows
private theorem box30243_2_gram2_run0_eq : (box30243_2_gram1_left.bind (run row30243Orientation.signs 7 0x3184643061a8a184548384534031)) = box30243_2_gram2_run0 := by decide +kernel

private theorem box30243_2_gram2_run : box30243_2_gram1_left.bind (run row30243Orientation.signs 7 0x3184643061a8a184548384534031) = box30243_2_gram2_run0 :=
  box30243_2_gram2_run0_eq

private def box30243_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram2_run0 0 0 1 3 (57834500794124) false).map Grid.toRows)
private def box30243_2_gram2_left : Option (Grid 12) := box30243_2_gram2_leftRows.map Grid.ofRows
private theorem box30243_2_gram2_left_eq : splitChild? row30243Orientation.signs box30243_2_gram2_run0 0 0 1 3 (57834500794124) false = box30243_2_gram2_left := by decide +kernel

private def box30243_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram2_run0 0 0 1 3 (57834500794124) true).map Grid.toRows)
private def box30243_2_gram2_right : Option (Grid 12) := box30243_2_gram2_rightRows.map Grid.ofRows
private theorem box30243_2_gram2_right_eq : splitChild? row30243Orientation.signs box30243_2_gram2_run0 0 0 1 3 (57834500794124) true = box30243_2_gram2_right := by decide +kernel

private def box30243_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram2_left.bind (run row30243Orientation.signs 29 0x4361643164a861a8a18643a5a184a3545483a5736152a6816481a3814381a571653161a8a186218581758265a184718384538153715354316130))).map Grid.toRows)
private def box30243_2_gram3_run0 : Option (Grid 12) := box30243_2_gram3_run0Rows.map Grid.ofRows
private theorem box30243_2_gram3_run0_eq : (box30243_2_gram2_left.bind (run row30243Orientation.signs 29 0x4361643164a861a8a18643a5a184a3545483a5736152a6816481a3814381a571653161a8a186218581758265a184718384538153715354316130)) = box30243_2_gram3_run0 := by decide +kernel

private theorem box30243_2_gram3_run : box30243_2_gram2_left.bind (run row30243Orientation.signs 29 0x4361643164a861a8a18643a5a184a3545483a5736152a6816481a3814381a571653161a8a186218581758265a184718384538153715354316130) = box30243_2_gram3_run0 :=
  box30243_2_gram3_run0_eq

def box30243_2_gram3 : Tree 12 := .close 29 0x4361643164a861a8a18643a5a184a3545483a5736152a6816481a3814381a571653161a8a186218581758265a184718384538153715354316130
private theorem box30243_2_gram3_checked : box30243_2_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram3_run (by decide +kernel)

private def box30243_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram2_right.bind (run row30243Orientation.signs 8 0x86a48453a68143816451653154316130))).map Grid.toRows)
private def box30243_2_gram4_run0 : Option (Grid 12) := box30243_2_gram4_run0Rows.map Grid.ofRows
private theorem box30243_2_gram4_run0_eq : (box30243_2_gram2_right.bind (run row30243Orientation.signs 8 0x86a48453a68143816451653154316130)) = box30243_2_gram4_run0 := by decide +kernel

private theorem box30243_2_gram4_run : box30243_2_gram2_right.bind (run row30243Orientation.signs 8 0x86a48453a68143816451653154316130) = box30243_2_gram4_run0 :=
  box30243_2_gram4_run0_eq

def box30243_2_gram4 : Tree 12 := .close 8 0x86a48453a68143816451653154316130
private theorem box30243_2_gram4_checked : box30243_2_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram4_run (by decide +kernel)

def box30243_2_gram2 : Tree 12 := .split 7 0x3184643061a8a184548384534031 1 3 (57834500794124) box30243_2_gram3 box30243_2_gram4
private theorem box30243_2_gram2_checked : box30243_2_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram2_run box30243_2_gram2_left_eq box30243_2_gram2_right_eq box30243_2_gram3_checked box30243_2_gram4_checked

private theorem box30243_2_gram5_run : box30243_2_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_2_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_2_gram1_right

private def box30243_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram1_right 0 0 1 3 (78484413731307) false).map Grid.toRows)
private def box30243_2_gram5_left : Option (Grid 12) := box30243_2_gram5_leftRows.map Grid.ofRows
private theorem box30243_2_gram5_left_eq : splitChild? row30243Orientation.signs box30243_2_gram1_right 0 0 1 3 (78484413731307) false = box30243_2_gram5_left := by decide +kernel

private def box30243_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram1_right 0 0 1 3 (78484413731307) true).map Grid.toRows)
private def box30243_2_gram5_right : Option (Grid 12) := box30243_2_gram5_rightRows.map Grid.ofRows
private theorem box30243_2_gram5_right_eq : splitChild? row30243Orientation.signs box30243_2_gram1_right 0 0 1 3 (78484413731307) true = box30243_2_gram5_right := by decide +kernel

private def box30243_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_2_gram6_run0 : Option (Grid 12) := box30243_2_gram6_run0Rows.map Grid.ofRows
private theorem box30243_2_gram6_run0_eq : (box30243_2_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_2_gram6_run0 := by decide +kernel

private theorem box30243_2_gram6_run : box30243_2_gram5_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_2_gram6_run0 :=
  box30243_2_gram6_run0_eq

private def box30243_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram6_run0 0 0 3 4 (11539687536457) false).map Grid.toRows)
private def box30243_2_gram6_left : Option (Grid 12) := box30243_2_gram6_leftRows.map Grid.ofRows
private theorem box30243_2_gram6_left_eq : splitChild? row30243Orientation.signs box30243_2_gram6_run0 0 0 3 4 (11539687536457) false = box30243_2_gram6_left := by decide +kernel

private def box30243_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram6_run0 0 0 3 4 (11539687536457) true).map Grid.toRows)
private def box30243_2_gram6_right : Option (Grid 12) := box30243_2_gram6_rightRows.map Grid.ofRows
private theorem box30243_2_gram6_right_eq : splitChild? row30243Orientation.signs box30243_2_gram6_run0 0 0 3 4 (11539687536457) true = box30243_2_gram6_right := by decide +kernel

private def box30243_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram6_left.bind (run row30243Orientation.signs 5 0x64306053504354314031))).map Grid.toRows)
private def box30243_2_gram7_run0 : Option (Grid 12) := box30243_2_gram7_run0Rows.map Grid.ofRows
private theorem box30243_2_gram7_run0_eq : (box30243_2_gram6_left.bind (run row30243Orientation.signs 5 0x64306053504354314031)) = box30243_2_gram7_run0 := by decide +kernel

private theorem box30243_2_gram7_run : box30243_2_gram6_left.bind (run row30243Orientation.signs 5 0x64306053504354314031) = box30243_2_gram7_run0 :=
  box30243_2_gram7_run0_eq

private def box30243_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram7_run0 0 0 1 3 (47118971827596) false).map Grid.toRows)
private def box30243_2_gram7_left : Option (Grid 12) := box30243_2_gram7_leftRows.map Grid.ofRows
private theorem box30243_2_gram7_left_eq : splitChild? row30243Orientation.signs box30243_2_gram7_run0 0 0 1 3 (47118971827596) false = box30243_2_gram7_left := by decide +kernel

private def box30243_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram7_run0 0 0 1 3 (47118971827596) true).map Grid.toRows)
private def box30243_2_gram7_right : Option (Grid 12) := box30243_2_gram7_rightRows.map Grid.ofRows
private theorem box30243_2_gram7_right_eq : splitChild? row30243Orientation.signs box30243_2_gram7_run0 0 0 1 3 (47118971827596) true = box30243_2_gram7_right := by decide +kernel

private def box30243_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram7_left.bind (run row30243Orientation.signs 32 0x806380535062605260a8a086a054a573a0636543506260818631653164ba61a8a184a354a5736152a681a341863165318031217061a8b497a1868175a184a5748453745371535041543140316130))).map Grid.toRows)
private def box30243_2_gram8_run0 : Option (Grid 12) := box30243_2_gram8_run0Rows.map Grid.ofRows
private theorem box30243_2_gram8_run0_eq : (box30243_2_gram7_left.bind (run row30243Orientation.signs 32 0x806380535062605260a8a086a054a573a0636543506260818631653164ba61a8a184a354a5736152a681a341863165318031217061a8b497a1868175a184a5748453745371535041543140316130)) = box30243_2_gram8_run0 := by decide +kernel

private def box30243_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram8_run0.bind (run row30243Orientation.signs 7 0x806380535062605260a8a086a054))).map Grid.toRows)
private def box30243_2_gram8_run32 : Option (Grid 12) := box30243_2_gram8_run32Rows.map Grid.ofRows
private theorem box30243_2_gram8_run32_eq : (box30243_2_gram8_run0.bind (run row30243Orientation.signs 7 0x806380535062605260a8a086a054)) = box30243_2_gram8_run32 := by decide +kernel

private theorem box30243_2_gram8_run : box30243_2_gram7_left.bind (run row30243Orientation.signs 39 0x806380535062605260a8a086a054a573a0636543506260818631653164ba61a8a184a354a5736152a681a341863165318031217061a8b497a1868175a184a5748453745371535041543140316130) = box30243_2_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0x806380535062605260a8a086a054a573a0636543506260818631653164ba61a8a184a354a5736152a681a341863165318031217061a8b497a1868175a184a5748453745371535041543140316130 box30243_2_gram8_run0_eq (box30243_2_gram8_run32_eq)

def box30243_2_gram8 : Tree 12 := .close 39 0x806380535062605260a8a086a054a573a0636543506260818631653164ba61a8a184a354a5736152a681a341863165318031217061a8b497a1868175a184a5748453745371535041543140316130
private theorem box30243_2_gram8_checked : box30243_2_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram8_run (by decide +kernel)

private def box30243_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram7_right.bind (run row30243Orientation.signs 18 0xa461a6416431613064ba61a8b497a186a18484537453815360535043a681543140316130))).map Grid.toRows)
private def box30243_2_gram9_run0 : Option (Grid 12) := box30243_2_gram9_run0Rows.map Grid.ofRows
private theorem box30243_2_gram9_run0_eq : (box30243_2_gram7_right.bind (run row30243Orientation.signs 18 0xa461a6416431613064ba61a8b497a186a18484537453815360535043a681543140316130)) = box30243_2_gram9_run0 := by decide +kernel

private theorem box30243_2_gram9_run : box30243_2_gram7_right.bind (run row30243Orientation.signs 18 0xa461a6416431613064ba61a8b497a186a18484537453815360535043a681543140316130) = box30243_2_gram9_run0 :=
  box30243_2_gram9_run0_eq

def box30243_2_gram9 : Tree 12 := .close 18 0xa461a6416431613064ba61a8b497a186a18484537453815360535043a681543140316130
private theorem box30243_2_gram9_checked : box30243_2_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram9_run (by decide +kernel)

def box30243_2_gram7 : Tree 12 := .split 5 0x64306053504354314031 1 3 (47118971827596) box30243_2_gram8 box30243_2_gram9
private theorem box30243_2_gram7_checked : box30243_2_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram7_run box30243_2_gram7_left_eq box30243_2_gram7_right_eq box30243_2_gram8_checked box30243_2_gram9_checked

private def box30243_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431))).map Grid.toRows)
private def box30243_2_gram10_run0 : Option (Grid 12) := box30243_2_gram10_run0Rows.map Grid.ofRows
private theorem box30243_2_gram10_run0_eq : (box30243_2_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431)) = box30243_2_gram10_run0 := by decide +kernel

private theorem box30243_2_gram10_run : box30243_2_gram6_right.bind (run row30243Orientation.signs 3 0x918484535431) = box30243_2_gram10_run0 :=
  box30243_2_gram10_run0_eq

private def box30243_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram10_run0 0 0 1 3 (47118971827596) false).map Grid.toRows)
private def box30243_2_gram10_left : Option (Grid 12) := box30243_2_gram10_leftRows.map Grid.ofRows
private theorem box30243_2_gram10_left_eq : splitChild? row30243Orientation.signs box30243_2_gram10_run0 0 0 1 3 (47118971827596) false = box30243_2_gram10_left := by decide +kernel

private def box30243_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram10_run0 0 0 1 3 (47118971827596) true).map Grid.toRows)
private def box30243_2_gram10_right : Option (Grid 12) := box30243_2_gram10_rightRows.map Grid.ofRows
private theorem box30243_2_gram10_right_eq : splitChild? row30243Orientation.signs box30243_2_gram10_run0 0 0 1 3 (47118971827596) true = box30243_2_gram10_right := by decide +kernel

private def box30243_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram10_left.bind (run row30243Orientation.signs 32 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573914393819631a354a57391439381a354a57391439381a35460839143a681938180312170643061a88175a574a174a154745371539143a6819381543140316130))).map Grid.toRows)
private def box30243_2_gram11_run0 : Option (Grid 12) := box30243_2_gram11_run0Rows.map Grid.ofRows
private theorem box30243_2_gram11_run0_eq : (box30243_2_gram10_left.bind (run row30243Orientation.signs 32 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573914393819631a354a57391439381a354a57391439381a35460839143a681938180312170643061a88175a574a174a154745371539143a6819381543140316130)) = box30243_2_gram11_run0 := by decide +kernel

private def box30243_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram11_run0.bind (run row30243Orientation.signs 32 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573))).map Grid.toRows)
private def box30243_2_gram11_run32 : Option (Grid 12) := box30243_2_gram11_run32Rows.map Grid.ofRows
private theorem box30243_2_gram11_run32_eq : (box30243_2_gram11_run0.bind (run row30243Orientation.signs 32 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573)) = box30243_2_gram11_run32 := by decide +kernel

private def box30243_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram11_run32.bind (run row30243Orientation.signs 28 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681))).map Grid.toRows)
private def box30243_2_gram11_run64 : Option (Grid 12) := box30243_2_gram11_run64Rows.map Grid.ofRows
private theorem box30243_2_gram11_run64_eq : (box30243_2_gram11_run32.bind (run row30243Orientation.signs 28 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681)) = box30243_2_gram11_run64 := by decide +kernel

private theorem box30243_2_gram11_run : box30243_2_gram10_left.bind (run row30243Orientation.signs 92 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573914393819631a354a57391439381a354a57391439381a35460839143a681938180312170643061a88175a574a174a154745371539143a6819381543140316130) = box30243_2_gram11_run64 :=
  run_from_eq row30243Orientation.signs 32 60 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573914393819631a354a57391439381a354a57391439381a35460839143a681938180312170643061a88175a574a174a154745371539143a6819381543140316130 box30243_2_gram11_run0_eq (run_from_eq row30243Orientation.signs 32 28 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573 box30243_2_gram11_run32_eq (box30243_2_gram11_run64_eq))

def box30243_2_gram11 : Tree 12 := .close 92 0x3194316491636143615296ba64baa6b9b4a965a8a9b6a981a681963186316431612096baa6b961a860a8a9b6a186a573a063a981a6819681a04196318631a6b961a860a8a9b6a186a354a083a973a573a0639143a68193819631a6b961a8a9b6a186a354a973a573914393819631a6b9a9b6a354a973a573914393819631a354a57391439381a354a57391439381a35460839143a681938180312170643061a88175a574a174a154745371539143a6819381543140316130
private theorem box30243_2_gram11_checked : box30243_2_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram11_run (by decide +kernel)

private def box30243_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram10_right.bind (run row30243Orientation.signs 27 0x431040a7a0868673706376536052a6817681a0816081a0516531803150316130a1868175a17474537153615360535043543140316130))).map Grid.toRows)
private def box30243_2_gram12_run0 : Option (Grid 12) := box30243_2_gram12_run0Rows.map Grid.ofRows
private theorem box30243_2_gram12_run0_eq : (box30243_2_gram10_right.bind (run row30243Orientation.signs 27 0x431040a7a0868673706376536052a6817681a0816081a0516531803150316130a1868175a17474537153615360535043543140316130)) = box30243_2_gram12_run0 := by decide +kernel

private theorem box30243_2_gram12_run : box30243_2_gram10_right.bind (run row30243Orientation.signs 27 0x431040a7a0868673706376536052a6817681a0816081a0516531803150316130a1868175a17474537153615360535043543140316130) = box30243_2_gram12_run0 :=
  box30243_2_gram12_run0_eq

def box30243_2_gram12 : Tree 12 := .close 27 0x431040a7a0868673706376536052a6817681a0816081a0516531803150316130a1868175a17474537153615360535043543140316130
private theorem box30243_2_gram12_checked : box30243_2_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram12_run (by decide +kernel)

def box30243_2_gram10 : Tree 12 := .split 3 0x918484535431 1 3 (47118971827596) box30243_2_gram11 box30243_2_gram12
private theorem box30243_2_gram10_checked : box30243_2_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_2_gram10_run box30243_2_gram10_left_eq box30243_2_gram10_right_eq box30243_2_gram11_checked box30243_2_gram12_checked

def box30243_2_gram6 : Tree 12 := .split 3 0x817571537183 3 4 (11539687536457) box30243_2_gram7 box30243_2_gram10
private theorem box30243_2_gram6_checked : box30243_2_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram6_run box30243_2_gram6_left_eq box30243_2_gram6_right_eq box30243_2_gram7_checked box30243_2_gram10_checked

private def box30243_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_2_gram13_run0 : Option (Grid 12) := box30243_2_gram13_run0Rows.map Grid.ofRows
private theorem box30243_2_gram13_run0_eq : (box30243_2_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_2_gram13_run0 := by decide +kernel

private theorem box30243_2_gram13_run : box30243_2_gram5_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_2_gram13_run0 :=
  box30243_2_gram13_run0_eq

def box30243_2_gram13 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_2_gram13_checked : box30243_2_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram13_run (by decide +kernel)

def box30243_2_gram5 : Tree 12 := .split 0 0x0 1 3 (78484413731307) box30243_2_gram6 box30243_2_gram13
private theorem box30243_2_gram5_checked : box30243_2_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_2_gram5_run box30243_2_gram5_left_eq box30243_2_gram5_right_eq box30243_2_gram6_checked box30243_2_gram13_checked

def box30243_2_gram1 : Tree 12 := .split 0 0x0 3 4 (-27131613128114) box30243_2_gram2 box30243_2_gram5
private theorem box30243_2_gram1_checked : box30243_2_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram1_run box30243_2_gram1_left_eq box30243_2_gram1_right_eq box30243_2_gram2_checked box30243_2_gram5_checked

private theorem box30243_2_gram14_run : box30243_2_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_2_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_2_gram0_right

private def box30243_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_right 0 0 3 4 (127553589530170) false).map Grid.toRows)
private def box30243_2_gram14_left : Option (Grid 12) := box30243_2_gram14_leftRows.map Grid.ofRows
private theorem box30243_2_gram14_left_eq : splitChild? row30243Orientation.signs box30243_2_gram0_right 0 0 3 4 (127553589530170) false = box30243_2_gram14_left := by decide +kernel

private def box30243_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram0_right 0 0 3 4 (127553589530170) true).map Grid.toRows)
private def box30243_2_gram14_right : Option (Grid 12) := box30243_2_gram14_rightRows.map Grid.ofRows
private theorem box30243_2_gram14_right_eq : splitChild? row30243Orientation.signs box30243_2_gram0_right 0 0 3 4 (127553589530170) true = box30243_2_gram14_right := by decide +kernel

private theorem box30243_2_gram15_run : box30243_2_gram14_left.bind (run row30243Orientation.signs 0 0x0) = box30243_2_gram14_left :=
  run_from_zero row30243Orientation.signs 0 box30243_2_gram14_left

private def box30243_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram14_left 0 0 1 3 (78484413731307) false).map Grid.toRows)
private def box30243_2_gram15_left : Option (Grid 12) := box30243_2_gram15_leftRows.map Grid.ofRows
private theorem box30243_2_gram15_left_eq : splitChild? row30243Orientation.signs box30243_2_gram14_left 0 0 1 3 (78484413731307) false = box30243_2_gram15_left := by decide +kernel

private def box30243_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram14_left 0 0 1 3 (78484413731307) true).map Grid.toRows)
private def box30243_2_gram15_right : Option (Grid 12) := box30243_2_gram15_rightRows.map Grid.ofRows
private theorem box30243_2_gram15_right_eq : splitChild? row30243Orientation.signs box30243_2_gram14_left 0 0 1 3 (78484413731307) true = box30243_2_gram15_right := by decide +kernel

private def box30243_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_2_gram16_run0 : Option (Grid 12) := box30243_2_gram16_run0Rows.map Grid.ofRows
private theorem box30243_2_gram16_run0_eq : (box30243_2_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_2_gram16_run0 := by decide +kernel

private theorem box30243_2_gram16_run : box30243_2_gram15_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_2_gram16_run0 :=
  box30243_2_gram16_run0_eq

private def box30243_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram16_run0 0 0 3 4 (88882288865599) false).map Grid.toRows)
private def box30243_2_gram16_left : Option (Grid 12) := box30243_2_gram16_leftRows.map Grid.ofRows
private theorem box30243_2_gram16_left_eq : splitChild? row30243Orientation.signs box30243_2_gram16_run0 0 0 3 4 (88882288865599) false = box30243_2_gram16_left := by decide +kernel

private def box30243_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram16_run0 0 0 3 4 (88882288865599) true).map Grid.toRows)
private def box30243_2_gram16_right : Option (Grid 12) := box30243_2_gram16_rightRows.map Grid.ofRows
private theorem box30243_2_gram16_right_eq : splitChild? row30243Orientation.signs box30243_2_gram16_run0 0 0 3 4 (88882288865599) true = box30243_2_gram16_right := by decide +kernel

private def box30243_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram16_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143938191439381918484538431))).map Grid.toRows)
private def box30243_2_gram17_run0 : Option (Grid 12) := box30243_2_gram17_run0Rows.map Grid.ofRows
private theorem box30243_2_gram17_run0_eq : (box30243_2_gram16_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143938191439381918484538431)) = box30243_2_gram17_run0 := by decide +kernel

private theorem box30243_2_gram17_run : box30243_2_gram16_left.bind (run row30243Orientation.signs 15 0x914393819143938191439381914393819143938191439381918484538431) = box30243_2_gram17_run0 :=
  box30243_2_gram17_run0_eq

private def box30243_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram17_run0 0 0 1 3 (47118971827596) false).map Grid.toRows)
private def box30243_2_gram17_left : Option (Grid 12) := box30243_2_gram17_leftRows.map Grid.ofRows
private theorem box30243_2_gram17_left_eq : splitChild? row30243Orientation.signs box30243_2_gram17_run0 0 0 1 3 (47118971827596) false = box30243_2_gram17_left := by decide +kernel

private def box30243_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram17_run0 0 0 1 3 (47118971827596) true).map Grid.toRows)
private def box30243_2_gram17_right : Option (Grid 12) := box30243_2_gram17_rightRows.map Grid.ofRows
private theorem box30243_2_gram17_right_eq : splitChild? row30243Orientation.signs box30243_2_gram17_run0 0 0 1 3 (47118971827596) true = box30243_2_gram17_right := by decide +kernel

private def box30243_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram17_left.bind (run row30243Orientation.signs 10 0x9381914393819143938181757153914393816130))).map Grid.toRows)
private def box30243_2_gram18_run0 : Option (Grid 12) := box30243_2_gram18_run0Rows.map Grid.ofRows
private theorem box30243_2_gram18_run0_eq : (box30243_2_gram17_left.bind (run row30243Orientation.signs 10 0x9381914393819143938181757153914393816130)) = box30243_2_gram18_run0 := by decide +kernel

private theorem box30243_2_gram18_run : box30243_2_gram17_left.bind (run row30243Orientation.signs 10 0x9381914393819143938181757153914393816130) = box30243_2_gram18_run0 :=
  box30243_2_gram18_run0_eq

private def box30243_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram18_run0 0 0 3 4 (69546638533313) false).map Grid.toRows)
private def box30243_2_gram18_left : Option (Grid 12) := box30243_2_gram18_leftRows.map Grid.ofRows
private theorem box30243_2_gram18_left_eq : splitChild? row30243Orientation.signs box30243_2_gram18_run0 0 0 3 4 (69546638533313) false = box30243_2_gram18_left := by decide +kernel

private def box30243_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram18_run0 0 0 3 4 (69546638533313) true).map Grid.toRows)
private def box30243_2_gram18_right : Option (Grid 12) := box30243_2_gram18_rightRows.map Grid.ofRows
private theorem box30243_2_gram18_right_eq : splitChild? row30243Orientation.signs box30243_2_gram18_run0 0 0 3 4 (69546638533313) true = box30243_2_gram18_right := by decide +kernel

private def box30243_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram18_left.bind (run row30243Orientation.signs 21 0x96baa6b9a9b6a974963196baa6b9a9b6a98491438491a981a6819381963161a8a1748453745391435431))).map Grid.toRows)
private def box30243_2_gram19_run0 : Option (Grid 12) := box30243_2_gram19_run0Rows.map Grid.ofRows
private theorem box30243_2_gram19_run0_eq : (box30243_2_gram18_left.bind (run row30243Orientation.signs 21 0x96baa6b9a9b6a974963196baa6b9a9b6a98491438491a981a6819381963161a8a1748453745391435431)) = box30243_2_gram19_run0 := by decide +kernel

private theorem box30243_2_gram19_run : box30243_2_gram18_left.bind (run row30243Orientation.signs 21 0x96baa6b9a9b6a974963196baa6b9a9b6a98491438491a981a6819381963161a8a1748453745391435431) = box30243_2_gram19_run0 :=
  box30243_2_gram19_run0_eq

def box30243_2_gram19 : Tree 12 := .close 21 0x96baa6b9a9b6a974963196baa6b9a9b6a98491438491a981a6819381963161a8a1748453745391435431
private theorem box30243_2_gram19_checked : box30243_2_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram19_run (by decide +kernel)

private def box30243_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram18_right.bind (run row30243Orientation.signs 10 0x3154549395839341938595839543914393415431))).map Grid.toRows)
private def box30243_2_gram20_run0 : Option (Grid 12) := box30243_2_gram20_run0Rows.map Grid.ofRows
private theorem box30243_2_gram20_run0_eq : (box30243_2_gram18_right.bind (run row30243Orientation.signs 10 0x3154549395839341938595839543914393415431)) = box30243_2_gram20_run0 := by decide +kernel

private theorem box30243_2_gram20_run : box30243_2_gram18_right.bind (run row30243Orientation.signs 10 0x3154549395839341938595839543914393415431) = box30243_2_gram20_run0 :=
  box30243_2_gram20_run0_eq

def box30243_2_gram20 : Tree 12 := .close 10 0x3154549395839341938595839543914393415431
private theorem box30243_2_gram20_checked : box30243_2_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram20_run (by decide +kernel)

def box30243_2_gram18 : Tree 12 := .split 10 0x9381914393819143938181757153914393816130 3 4 (69546638533313) box30243_2_gram19 box30243_2_gram20
private theorem box30243_2_gram18_checked : box30243_2_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram18_run box30243_2_gram18_left_eq box30243_2_gram18_right_eq box30243_2_gram19_checked box30243_2_gram20_checked

private def box30243_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram17_right.bind (run row30243Orientation.signs 21 0x86b98673765396817681b86165316130b1a8a1868175b194715361536053914350439381543140316130))).map Grid.toRows)
private def box30243_2_gram21_run0 : Option (Grid 12) := box30243_2_gram21_run0Rows.map Grid.ofRows
private theorem box30243_2_gram21_run0_eq : (box30243_2_gram17_right.bind (run row30243Orientation.signs 21 0x86b98673765396817681b86165316130b1a8a1868175b194715361536053914350439381543140316130)) = box30243_2_gram21_run0 := by decide +kernel

private theorem box30243_2_gram21_run : box30243_2_gram17_right.bind (run row30243Orientation.signs 21 0x86b98673765396817681b86165316130b1a8a1868175b194715361536053914350439381543140316130) = box30243_2_gram21_run0 :=
  box30243_2_gram21_run0_eq

def box30243_2_gram21 : Tree 12 := .close 21 0x86b98673765396817681b86165316130b1a8a1868175b194715361536053914350439381543140316130
private theorem box30243_2_gram21_checked : box30243_2_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram21_run (by decide +kernel)

def box30243_2_gram17 : Tree 12 := .split 15 0x914393819143938191439381914393819143938191439381918484538431 1 3 (47118971827596) box30243_2_gram18 box30243_2_gram21
private theorem box30243_2_gram17_checked : box30243_2_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram17_run box30243_2_gram17_left_eq box30243_2_gram17_right_eq box30243_2_gram18_checked box30243_2_gram21_checked

private def box30243_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram16_right.bind (run row30243Orientation.signs 6 0x61a893819184548384538431))).map Grid.toRows)
private def box30243_2_gram22_run0 : Option (Grid 12) := box30243_2_gram22_run0Rows.map Grid.ofRows
private theorem box30243_2_gram22_run0_eq : (box30243_2_gram16_right.bind (run row30243Orientation.signs 6 0x61a893819184548384538431)) = box30243_2_gram22_run0 := by decide +kernel

private theorem box30243_2_gram22_run : box30243_2_gram16_right.bind (run row30243Orientation.signs 6 0x61a893819184548384538431) = box30243_2_gram22_run0 :=
  box30243_2_gram22_run0_eq

private def box30243_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram22_run0 0 0 1 3 (47118971827596) false).map Grid.toRows)
private def box30243_2_gram22_left : Option (Grid 12) := box30243_2_gram22_leftRows.map Grid.ofRows
private theorem box30243_2_gram22_left_eq : splitChild? row30243Orientation.signs box30243_2_gram22_run0 0 0 1 3 (47118971827596) false = box30243_2_gram22_left := by decide +kernel

private def box30243_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram22_run0 0 0 1 3 (47118971827596) true).map Grid.toRows)
private def box30243_2_gram22_right : Option (Grid 12) := box30243_2_gram22_rightRows.map Grid.ofRows
private theorem box30243_2_gram22_right_eq : splitChild? row30243Orientation.signs box30243_2_gram22_run0 0 0 1 3 (47118971827596) true = box30243_2_gram22_right := by decide +kernel

private def box30243_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram22_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341))).map Grid.toRows)
private def box30243_2_gram23_run0 : Option (Grid 12) := box30243_2_gram23_run0Rows.map Grid.ofRows
private theorem box30243_2_gram23_run0_eq : (box30243_2_gram22_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341)) = box30243_2_gram23_run0 := by decide +kernel

private theorem box30243_2_gram23_run : box30243_2_gram22_left.bind (run row30243Orientation.signs 9 0x319491839381934181757153914393819341) = box30243_2_gram23_run0 :=
  box30243_2_gram23_run0_eq

def box30243_2_gram23 : Tree 12 := .close 9 0x319491839381934181757153914393819341
private theorem box30243_2_gram23_checked : box30243_2_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram23_run (by decide +kernel)

private def box30243_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram22_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096ba86b9b1a8b198a9b6a1868673765391436052a981a6819681768193816081b86150316130b1a85087a1868175b194917474537153615391436081543180316130))).map Grid.toRows)
private def box30243_2_gram24_run0 : Option (Grid 12) := box30243_2_gram24_run0Rows.map Grid.ofRows
private theorem box30243_2_gram24_run0_eq : (box30243_2_gram22_right.bind (run row30243Orientation.signs 32 0xb8968673765396b19681b8616531613096ba86b9b1a8b198a9b6a1868673765391436052a981a6819681768193816081b86150316130b1a85087a1868175b194917474537153615391436081543180316130)) = box30243_2_gram24_run0 := by decide +kernel

private def box30243_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram24_run0.bind (run row30243Orientation.signs 9 0xb8968673765396b19681b8616531613096ba))).map Grid.toRows)
private def box30243_2_gram24_run32 : Option (Grid 12) := box30243_2_gram24_run32Rows.map Grid.ofRows
private theorem box30243_2_gram24_run32_eq : (box30243_2_gram24_run0.bind (run row30243Orientation.signs 9 0xb8968673765396b19681b8616531613096ba)) = box30243_2_gram24_run32 := by decide +kernel

private theorem box30243_2_gram24_run : box30243_2_gram22_right.bind (run row30243Orientation.signs 41 0xb8968673765396b19681b8616531613096ba86b9b1a8b198a9b6a1868673765391436052a981a6819681768193816081b86150316130b1a85087a1868175b194917474537153615391436081543180316130) = box30243_2_gram24_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0xb8968673765396b19681b8616531613096ba86b9b1a8b198a9b6a1868673765391436052a981a6819681768193816081b86150316130b1a85087a1868175b194917474537153615391436081543180316130 box30243_2_gram24_run0_eq (box30243_2_gram24_run32_eq)

def box30243_2_gram24 : Tree 12 := .close 41 0xb8968673765396b19681b8616531613096ba86b9b1a8b198a9b6a1868673765391436052a981a6819681768193816081b86150316130b1a85087a1868175b194917474537153615391436081543180316130
private theorem box30243_2_gram24_checked : box30243_2_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram24_run (by decide +kernel)

def box30243_2_gram22 : Tree 12 := .split 6 0x61a893819184548384538431 1 3 (47118971827596) box30243_2_gram23 box30243_2_gram24
private theorem box30243_2_gram22_checked : box30243_2_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_2_gram22_run box30243_2_gram22_left_eq box30243_2_gram22_right_eq box30243_2_gram23_checked box30243_2_gram24_checked

def box30243_2_gram16 : Tree 12 := .split 3 0x817571537183 3 4 (88882288865599) box30243_2_gram17 box30243_2_gram22
private theorem box30243_2_gram16_checked : box30243_2_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram16_run box30243_2_gram16_left_eq box30243_2_gram16_right_eq box30243_2_gram17_checked box30243_2_gram22_checked

private def box30243_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_2_gram25_run0 : Option (Grid 12) := box30243_2_gram25_run0Rows.map Grid.ofRows
private theorem box30243_2_gram25_run0_eq : (box30243_2_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_2_gram25_run0 := by decide +kernel

private theorem box30243_2_gram25_run : box30243_2_gram15_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_2_gram25_run0 :=
  box30243_2_gram25_run0_eq

def box30243_2_gram25 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_2_gram25_checked : box30243_2_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram25_run (by decide +kernel)

def box30243_2_gram15 : Tree 12 := .split 0 0x0 1 3 (78484413731307) box30243_2_gram16 box30243_2_gram25
private theorem box30243_2_gram15_checked : box30243_2_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram15_run box30243_2_gram15_left_eq box30243_2_gram15_right_eq box30243_2_gram16_checked box30243_2_gram25_checked

private theorem box30243_2_gram26_run : box30243_2_gram14_right.bind (run row30243Orientation.signs 0 0x0) = box30243_2_gram14_right :=
  run_from_zero row30243Orientation.signs 0 box30243_2_gram14_right

private def box30243_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram14_right 0 0 1 3 (78484413731307) false).map Grid.toRows)
private def box30243_2_gram26_left : Option (Grid 12) := box30243_2_gram26_leftRows.map Grid.ofRows
private theorem box30243_2_gram26_left_eq : splitChild? row30243Orientation.signs box30243_2_gram14_right 0 0 1 3 (78484413731307) false = box30243_2_gram26_left := by decide +kernel

private def box30243_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram14_right 0 0 1 3 (78484413731307) true).map Grid.toRows)
private def box30243_2_gram26_right : Option (Grid 12) := box30243_2_gram26_rightRows.map Grid.ofRows
private theorem box30243_2_gram26_right_eq : splitChild? row30243Orientation.signs box30243_2_gram14_right 0 0 1 3 (78484413731307) true = box30243_2_gram26_right := by decide +kernel

private def box30243_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram26_left.bind (run row30243Orientation.signs 4 0x9184715371834031))).map Grid.toRows)
private def box30243_2_gram27_run0 : Option (Grid 12) := box30243_2_gram27_run0Rows.map Grid.ofRows
private theorem box30243_2_gram27_run0_eq : (box30243_2_gram26_left.bind (run row30243Orientation.signs 4 0x9184715371834031)) = box30243_2_gram27_run0 := by decide +kernel

private theorem box30243_2_gram27_run : box30243_2_gram26_left.bind (run row30243Orientation.signs 4 0x9184715371834031) = box30243_2_gram27_run0 :=
  box30243_2_gram27_run0_eq

private def box30243_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram27_run0 0 0 3 4 (166224890194741) false).map Grid.toRows)
private def box30243_2_gram27_left : Option (Grid 12) := box30243_2_gram27_leftRows.map Grid.ofRows
private theorem box30243_2_gram27_left_eq : splitChild? row30243Orientation.signs box30243_2_gram27_run0 0 0 3 4 (166224890194741) false = box30243_2_gram27_left := by decide +kernel

private def box30243_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram27_run0 0 0 3 4 (166224890194741) true).map Grid.toRows)
private def box30243_2_gram27_right : Option (Grid 12) := box30243_2_gram27_rightRows.map Grid.ofRows
private theorem box30243_2_gram27_right_eq : splitChild? row30243Orientation.signs box30243_2_gram27_run0 0 0 3 4 (166224890194741) true = box30243_2_gram27_right := by decide +kernel

private def box30243_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram27_left.bind (run row30243Orientation.signs 4 0x5471918474838431))).map Grid.toRows)
private def box30243_2_gram28_run0 : Option (Grid 12) := box30243_2_gram28_run0Rows.map Grid.ofRows
private theorem box30243_2_gram28_run0_eq : (box30243_2_gram27_left.bind (run row30243Orientation.signs 4 0x5471918474838431)) = box30243_2_gram28_run0 := by decide +kernel

private theorem box30243_2_gram28_run : box30243_2_gram27_left.bind (run row30243Orientation.signs 4 0x5471918474838431) = box30243_2_gram28_run0 :=
  box30243_2_gram28_run0_eq

private def box30243_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram28_run0 0 0 1 3 (50011622493925) false).map Grid.toRows)
private def box30243_2_gram28_left : Option (Grid 12) := box30243_2_gram28_leftRows.map Grid.ofRows
private theorem box30243_2_gram28_left_eq : splitChild? row30243Orientation.signs box30243_2_gram28_run0 0 0 1 3 (50011622493925) false = box30243_2_gram28_left := by decide +kernel

private def box30243_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_2_gram28_run0 0 0 1 3 (50011622493925) true).map Grid.toRows)
private def box30243_2_gram28_right : Option (Grid 12) := box30243_2_gram28_rightRows.map Grid.ofRows
private theorem box30243_2_gram28_right_eq : splitChild? row30243Orientation.signs box30243_2_gram28_run0 0 0 1 3 (50011622493925) true = box30243_2_gram28_right := by decide +kernel

private def box30243_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram28_left.bind (run row30243Orientation.signs 5 0x31949183815393819341))).map Grid.toRows)
private def box30243_2_gram29_run0 : Option (Grid 12) := box30243_2_gram29_run0Rows.map Grid.ofRows
private theorem box30243_2_gram29_run0_eq : (box30243_2_gram28_left.bind (run row30243Orientation.signs 5 0x31949183815393819341)) = box30243_2_gram29_run0 := by decide +kernel

private theorem box30243_2_gram29_run : box30243_2_gram28_left.bind (run row30243Orientation.signs 5 0x31949183815393819341) = box30243_2_gram29_run0 :=
  box30243_2_gram29_run0_eq

def box30243_2_gram29 : Tree 12 := .close 5 0x31949183815393819341
private theorem box30243_2_gram29_checked : box30243_2_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box30243_2_gram29_run (by decide +kernel)

private def box30243_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram28_right.bind (run row30243Orientation.signs 10 0x3154549395839381934181759174745371535431))).map Grid.toRows)
private def box30243_2_gram30_run0 : Option (Grid 12) := box30243_2_gram30_run0Rows.map Grid.ofRows
private theorem box30243_2_gram30_run0_eq : (box30243_2_gram28_right.bind (run row30243Orientation.signs 10 0x3154549395839381934181759174745371535431)) = box30243_2_gram30_run0 := by decide +kernel

private theorem box30243_2_gram30_run : box30243_2_gram28_right.bind (run row30243Orientation.signs 10 0x3154549395839381934181759174745371535431) = box30243_2_gram30_run0 :=
  box30243_2_gram30_run0_eq

def box30243_2_gram30 : Tree 12 := .close 10 0x3154549395839381934181759174745371535431
private theorem box30243_2_gram30_checked : box30243_2_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram30_run (by decide +kernel)

def box30243_2_gram28 : Tree 12 := .split 4 0x5471918474838431 1 3 (50011622493925) box30243_2_gram29 box30243_2_gram30
private theorem box30243_2_gram28_checked : box30243_2_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram28_run box30243_2_gram28_left_eq box30243_2_gram28_right_eq box30243_2_gram29_checked box30243_2_gram30_checked

private def box30243_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram27_right.bind (run row30243Orientation.signs 11 0x75415431319881759374917471545473745354717430))).map Grid.toRows)
private def box30243_2_gram31_run0 : Option (Grid 12) := box30243_2_gram31_run0Rows.map Grid.ofRows
private theorem box30243_2_gram31_run0_eq : (box30243_2_gram27_right.bind (run row30243Orientation.signs 11 0x75415431319881759374917471545473745354717430)) = box30243_2_gram31_run0 := by decide +kernel

private theorem box30243_2_gram31_run : box30243_2_gram27_right.bind (run row30243Orientation.signs 11 0x75415431319881759374917471545473745354717430) = box30243_2_gram31_run0 :=
  box30243_2_gram31_run0_eq

def box30243_2_gram31 : Tree 12 := .close 11 0x75415431319881759374917471545473745354717430
private theorem box30243_2_gram31_checked : box30243_2_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram31_run (by decide +kernel)

def box30243_2_gram27 : Tree 12 := .split 4 0x9184715371834031 3 4 (166224890194741) box30243_2_gram28 box30243_2_gram31
private theorem box30243_2_gram27_checked : box30243_2_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box30243_2_gram27_run box30243_2_gram27_left_eq box30243_2_gram27_right_eq box30243_2_gram28_checked box30243_2_gram31_checked

private def box30243_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_2_gram26_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210))).map Grid.toRows)
private def box30243_2_gram32_run0 : Option (Grid 12) := box30243_2_gram32_run0Rows.map Grid.ofRows
private theorem box30243_2_gram32_run0_eq : (box30243_2_gram26_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210)) = box30243_2_gram32_run0 := by decide +kernel

private theorem box30243_2_gram32_run : box30243_2_gram26_right.bind (run row30243Orientation.signs 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210) = box30243_2_gram32_run0 :=
  box30243_2_gram32_run0_eq

def box30243_2_gram32 : Tree 12 := .close 21 0x321021863285826586737653825382616531613021303210328776858265615321536032653161303210
private theorem box30243_2_gram32_checked : box30243_2_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_2_gram32_run (by decide +kernel)

def box30243_2_gram26 : Tree 12 := .split 0 0x0 1 3 (78484413731307) box30243_2_gram27 box30243_2_gram32
private theorem box30243_2_gram26_checked : box30243_2_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30243_2_gram26_run box30243_2_gram26_left_eq box30243_2_gram26_right_eq box30243_2_gram27_checked box30243_2_gram32_checked

def box30243_2_gram14 : Tree 12 := .split 0 0x0 3 4 (127553589530170) box30243_2_gram15 box30243_2_gram26
private theorem box30243_2_gram14_checked : box30243_2_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_2_gram14_run box30243_2_gram14_left_eq box30243_2_gram14_right_eq box30243_2_gram15_checked box30243_2_gram26_checked

def box30243_2_gram0 : Tree 12 := .split 6 0x615321536053658243813180 3 4 (50210988201028) box30243_2_gram1 box30243_2_gram14
private theorem box30243_2_gram0_checked : box30243_2_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_2_start = true :=
  Tree.checkToFrom_split_eq box30243_2_gram0_run box30243_2_gram0_left_eq box30243_2_gram0_right_eq box30243_2_gram1_checked box30243_2_gram14_checked

def box30243_2 : CoherenceTree 12 := .box box30243_2_gram0

theorem box30243_2_checked : box30243_2.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30243_2_gram0)
    box30243_2_start_eq box30243_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
