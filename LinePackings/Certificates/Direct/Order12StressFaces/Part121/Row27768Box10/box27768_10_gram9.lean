module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram8_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210))).map Grid.toRows)
private def box27768_10_gram9_run0 : Option (Grid 12) := box27768_10_gram9_run0Rows.map Grid.ofRows
private theorem box27768_10_gram9_run0_eq : (box27768_10_gram8_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210)) = box27768_10_gram9_run0 := by decide +kernel

private theorem box27768_10_gram9_run : box27768_10_gram8_left.bind (run row27768Orientation.signs 7 0x82a773a2a3527642a27132505210) = box27768_10_gram9_run0 :=
  box27768_10_gram9_run0_eq

private def box27768_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram9_run0 0 0 0 5 (97075260746215) false).map Grid.toRows)
private def box27768_10_gram9_left : Option (Grid 12) := box27768_10_gram9_leftRows.map Grid.ofRows
private theorem box27768_10_gram9_left_eq : splitChild? row27768Orientation.signs box27768_10_gram9_run0 0 0 0 5 (97075260746215) false = box27768_10_gram9_left := by decide +kernel

private def box27768_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram9_run0 0 0 0 5 (97075260746215) true).map Grid.toRows)
private def box27768_10_gram9_right : Option (Grid 12) := box27768_10_gram9_rightRows.map Grid.ofRows
private theorem box27768_10_gram9_right_eq : splitChild? row27768Orientation.signs box27768_10_gram9_run0 0 0 0 5 (97075260746215) true = box27768_10_gram9_right := by decide +kernel

private def box27768_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram9_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b2647154a983925390536372a3526352a1529832753282a142514051a3217321532150219250325021505210))).map Grid.toRows)
private def box27768_10_gram10_run0 : Option (Grid 12) := box27768_10_gram10_run0Rows.map Grid.ofRows
private theorem box27768_10_gram10_run0_eq : (box27768_10_gram9_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b2647154a983925390536372a3526352a1529832753282a142514051a3217321532150219250325021505210)) = box27768_10_gram10_run0 := by decide +kernel

private def box27768_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram10_run0.bind (run row27768Orientation.signs 6 0xb3a8b365b593ba926372b362))).map Grid.toRows)
private def box27768_10_gram10_run32 : Option (Grid 12) := box27768_10_gram10_run32Rows.map Grid.ofRows
private theorem box27768_10_gram10_run32_eq : (box27768_10_gram10_run0.bind (run row27768Orientation.signs 6 0xb3a8b365b593ba926372b362)) = box27768_10_gram10_run32 := by decide +kernel

private theorem box27768_10_gram10_run : box27768_10_gram9_left.bind (run row27768Orientation.signs 38 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b2647154a983925390536372a3526352a1529832753282a142514051a3217321532150219250325021505210) = box27768_10_gram10_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b2647154a983925390536372a3526352a1529832753282a142514051a3217321532150219250325021505210 box27768_10_gram10_run0_eq (box27768_10_gram10_run32_eq)

def box27768_10_gram10 : Tree 12 := .close 38 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b2647154a983925390536372a3526352a1529832753282a142514051a3217321532150219250325021505210
private theorem box27768_10_gram10_checked : box27768_10_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram10_run (by decide +kernel)

private def box27768_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram9_right.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_10_gram11_run0 : Option (Grid 12) := box27768_10_gram11_run0Rows.map Grid.ofRows
private theorem box27768_10_gram11_run0_eq : (box27768_10_gram9_right.bind (run row27768Orientation.signs 1 0x4051)) = box27768_10_gram11_run0 := by decide +kernel

private theorem box27768_10_gram11_run : box27768_10_gram9_right.bind (run row27768Orientation.signs 1 0x4051) = box27768_10_gram11_run0 :=
  box27768_10_gram11_run0_eq

private def box27768_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram11_run0 0 0 1 2 (40591889804869) false).map Grid.toRows)
private def box27768_10_gram11_left : Option (Grid 12) := box27768_10_gram11_leftRows.map Grid.ofRows
private theorem box27768_10_gram11_left_eq : splitChild? row27768Orientation.signs box27768_10_gram11_run0 0 0 1 2 (40591889804869) false = box27768_10_gram11_left := by decide +kernel

private def box27768_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram11_run0 0 0 1 2 (40591889804869) true).map Grid.toRows)
private def box27768_10_gram11_right : Option (Grid 12) := box27768_10_gram11_rightRows.map Grid.ofRows
private theorem box27768_10_gram11_right_eq : splitChild? row27768Orientation.signs box27768_10_gram11_run0 0 0 1 2 (40591889804869) true = box27768_10_gram11_right := by decide +kernel

private def box27768_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram11_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_10_gram12_run0 : Option (Grid 12) := box27768_10_gram12_run0Rows.map Grid.ofRows
private theorem box27768_10_gram12_run0_eq : (box27768_10_gram11_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_10_gram12_run0 := by decide +kernel

private theorem box27768_10_gram12_run : box27768_10_gram11_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_10_gram12_run0 :=
  box27768_10_gram12_run0_eq

def box27768_10_gram12 : Tree 12 := .close 3 0x647242515210
private theorem box27768_10_gram12_checked : box27768_10_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram12_run (by decide +kernel)

private def box27768_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram11_right.bind (run row27768Orientation.signs 7 0xb264905363724251732153213210))).map Grid.toRows)
private def box27768_10_gram13_run0 : Option (Grid 12) := box27768_10_gram13_run0Rows.map Grid.ofRows
private theorem box27768_10_gram13_run0_eq : (box27768_10_gram11_right.bind (run row27768Orientation.signs 7 0xb264905363724251732153213210)) = box27768_10_gram13_run0 := by decide +kernel

private theorem box27768_10_gram13_run : box27768_10_gram11_right.bind (run row27768Orientation.signs 7 0xb264905363724251732153213210) = box27768_10_gram13_run0 :=
  box27768_10_gram13_run0_eq

private def box27768_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram13_run0 0 0 0 5 (107650095001886) false).map Grid.toRows)
private def box27768_10_gram13_left : Option (Grid 12) := box27768_10_gram13_leftRows.map Grid.ofRows
private theorem box27768_10_gram13_left_eq : splitChild? row27768Orientation.signs box27768_10_gram13_run0 0 0 0 5 (107650095001886) false = box27768_10_gram13_left := by decide +kernel

private def box27768_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram13_run0 0 0 0 5 (107650095001886) true).map Grid.toRows)
private def box27768_10_gram13_right : Option (Grid 12) := box27768_10_gram13_rightRows.map Grid.ofRows
private theorem box27768_10_gram13_right_eq : splitChild? row27768Orientation.signs box27768_10_gram13_run0 0 0 0 5 (107650095001886) true = box27768_10_gram13_right := by decide +kernel

private def box27768_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram13_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a9839253905363726072a352a15298327632753282a1a27175217321702143509540b264715470549253905364726372635260527532425140517521a32173215321325095405210))).map Grid.toRows)
private def box27768_10_gram14_run0 : Option (Grid 12) := box27768_10_gram14_run0Rows.map Grid.ofRows
private theorem box27768_10_gram14_run0_eq : (box27768_10_gram13_left.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a9839253905363726072a352a15298327632753282a1a27175217321702143509540b264715470549253905364726372635260527532425140517521a32173215321325095405210)) = box27768_10_gram14_run0 := by decide +kernel

private def box27768_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram14_run0.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a983925390536372))).map Grid.toRows)
private def box27768_10_gram14_run32 : Option (Grid 12) := box27768_10_gram14_run32Rows.map Grid.ofRows
private theorem box27768_10_gram14_run32_eq : (box27768_10_gram14_run0.bind (run row27768Orientation.signs 32 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a983925390536372)) = box27768_10_gram14_run32 := by decide +kernel

private def box27768_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram14_run32.bind (run row27768Orientation.signs 20 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5))).map Grid.toRows)
private def box27768_10_gram14_run64 : Option (Grid 12) := box27768_10_gram14_run64Rows.map Grid.ofRows
private theorem box27768_10_gram14_run64_eq : (box27768_10_gram14_run32.bind (run row27768Orientation.signs 20 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5)) = box27768_10_gram14_run64 := by decide +kernel

private theorem box27768_10_gram14_run : box27768_10_gram13_left.bind (run row27768Orientation.signs 84 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a9839253905363726072a352a15298327632753282a1a27175217321702143509540b264715470549253905364726372635260527532425140517521a32173215321325095405210) = box27768_10_gram14_run64 :=
  run_from_eq row27768Orientation.signs 32 52 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a9839253905363726072a352a15298327632753282a1a27175217321702143509540b264715470549253905364726372635260527532425140517521a32173215321325095405210 box27768_10_gram14_run0_eq (run_from_eq row27768Orientation.signs 32 20 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a983925390536372 box27768_10_gram14_run32_eq (box27768_10_gram14_run64_eq))

def box27768_10_gram14 : Tree 12 := .close 84 0xb3a8ba65b36563b4b593b4636372b362a6327632b281a271a3217321b490954063b9b3a8b0a882a5a09571548593b19381939053ba92b4926372b362b062a952a352a1529832a27175217321a02180218250915096409540b3a8915471548593a9839253905363726072a352a15298327632753282a1a27175217321702143509540b264715470549253905364726372635260527532425140517521a32173215321325095405210
private theorem box27768_10_gram14_checked : box27768_10_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram14_run (by decide +kernel)

private def box27768_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram13_right.bind (run row27768Orientation.signs 9 0x915490539540905363524051915095405310))).map Grid.toRows)
private def box27768_10_gram15_run0 : Option (Grid 12) := box27768_10_gram15_run0Rows.map Grid.ofRows
private theorem box27768_10_gram15_run0_eq : (box27768_10_gram13_right.bind (run row27768Orientation.signs 9 0x915490539540905363524051915095405310)) = box27768_10_gram15_run0 := by decide +kernel

private theorem box27768_10_gram15_run : box27768_10_gram13_right.bind (run row27768Orientation.signs 9 0x915490539540905363524051915095405310) = box27768_10_gram15_run0 :=
  box27768_10_gram15_run0_eq

private def box27768_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram15_run0 0 0 1 2 (48684975275178) false).map Grid.toRows)
private def box27768_10_gram15_left : Option (Grid 12) := box27768_10_gram15_leftRows.map Grid.ofRows
private theorem box27768_10_gram15_left_eq : splitChild? row27768Orientation.signs box27768_10_gram15_run0 0 0 1 2 (48684975275178) false = box27768_10_gram15_left := by decide +kernel

private def box27768_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram15_run0 0 0 1 2 (48684975275178) true).map Grid.toRows)
private def box27768_10_gram15_right : Option (Grid 12) := box27768_10_gram15_rightRows.map Grid.ofRows
private theorem box27768_10_gram15_right_eq : splitChild? row27768Orientation.signs box27768_10_gram15_run0 0 0 1 2 (48684975275178) true = box27768_10_gram15_right := by decide +kernel

private def box27768_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram15_left.bind (run row27768Orientation.signs 32 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a897647564965471546154b193a9839253647263726072b362b162a3526352a1526152704298327532703282a1a27142519231a321732153219540821052103210))).map Grid.toRows)
private def box27768_10_gram16_run0 : Option (Grid 12) := box27768_10_gram16_run0Rows.map Grid.ofRows
private theorem box27768_10_gram16_run0_eq : (box27768_10_gram15_left.bind (run row27768Orientation.signs 32 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a897647564965471546154b193a9839253647263726072b362b162a3526352a1526152704298327532703282a1a27142519231a321732153219540821052103210)) = box27768_10_gram16_run0 := by decide +kernel

private def box27768_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram16_run0.bind (run row27768Orientation.signs 32 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a8))).map Grid.toRows)
private def box27768_10_gram16_run32 : Option (Grid 12) := box27768_10_gram16_run32Rows.map Grid.ofRows
private theorem box27768_10_gram16_run32_eq : (box27768_10_gram16_run0.bind (run row27768Orientation.signs 32 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a8)) = box27768_10_gram16_run32 := by decide +kernel

private def box27768_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram16_run32.bind (run row27768Orientation.signs 4 0xba32ba81b281a271))).map Grid.toRows)
private def box27768_10_gram16_run64 : Option (Grid 12) := box27768_10_gram16_run64Rows.map Grid.ofRows
private theorem box27768_10_gram16_run64_eq : (box27768_10_gram16_run32.bind (run row27768Orientation.signs 4 0xba32ba81b281a271)) = box27768_10_gram16_run64 := by decide +kernel

private theorem box27768_10_gram16_run : box27768_10_gram15_left.bind (run row27768Orientation.signs 68 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a897647564965471546154b193a9839253647263726072b362b162a3526352a1526152704298327532703282a1a27142519231a321732153219540821052103210) = box27768_10_gram16_run64 :=
  run_from_eq row27768Orientation.signs 32 36 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a897647564965471546154b193a9839253647263726072b362b162a3526352a1526152704298327532703282a1a27142519231a321732153219540821052103210 box27768_10_gram16_run0_eq (run_from_eq row27768Orientation.signs 32 4 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a8 box27768_10_gram16_run32_eq (box27768_10_gram16_run64_eq))

def box27768_10_gram16 : Tree 12 := .close 68 0xba32ba81b281a2718271a321a3b8b3a882b6b17686a5b3657154b5938593b193ba83b783ba92b7926372b362a952a352a1529742763287a1b281a2718271a621752173216350b3a897647564965471546154b193a9839253647263726072b362b162a3526352a1526152704298327532703282a1a27142519231a321732153219540821052103210
private theorem box27768_10_gram16_checked : box27768_10_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram16_run (by decide +kernel)

private def box27768_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram15_right.bind (run row27768Orientation.signs 32 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792b36297427532b2818271a6217621a321732163219540b3a882b6b26497547154867392539053b1626352615276327532a2714251a32173215321954052103210))).map Grid.toRows)
private def box27768_10_gram17_run0 : Option (Grid 12) := box27768_10_gram17_run0Rows.map Grid.ofRows
private theorem box27768_10_gram17_run0_eq : (box27768_10_gram15_right.bind (run row27768Orientation.signs 32 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792b36297427532b2818271a6217621a321732163219540b3a882b6b26497547154867392539053b1626352615276327532a2714251a32173215321954052103210)) = box27768_10_gram17_run0 := by decide +kernel

private def box27768_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram17_run0.bind (run row27768Orientation.signs 12 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792))).map Grid.toRows)
private def box27768_10_gram17_run32 : Option (Grid 12) := box27768_10_gram17_run32Rows.map Grid.ofRows
private theorem box27768_10_gram17_run32_eq : (box27768_10_gram17_run0.bind (run row27768Orientation.signs 12 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792)) = box27768_10_gram17_run32 := by decide +kernel

private theorem box27768_10_gram17_run : box27768_10_gram15_right.bind (run row27768Orientation.signs 44 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792b36297427532b2818271a6217621a321732163219540b3a882b6b26497547154867392539053b1626352615276327532a2714251a32173215321954052103210) = box27768_10_gram17_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792b36297427532b2818271a6217621a321732163219540b3a882b6b26497547154867392539053b1626352615276327532a2714251a32173215321954052103210 box27768_10_gram17_run0_eq (box27768_10_gram17_run32_eq)

def box27768_10_gram17 : Tree 12 := .close 44 0xb162b132b231b3a8b176ba65b3657154b593b193b783b792b36297427532b2818271a6217621a321732163219540b3a882b6b26497547154867392539053b1626352615276327532a2714251a32173215321954052103210
private theorem box27768_10_gram17_checked : box27768_10_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram17_run (by decide +kernel)

def box27768_10_gram15 : Tree 12 := .split 9 0x915490539540905363524051915095405310 1 2 (48684975275178) box27768_10_gram16 box27768_10_gram17
private theorem box27768_10_gram15_checked : box27768_10_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram15_run box27768_10_gram15_left_eq box27768_10_gram15_right_eq box27768_10_gram16_checked box27768_10_gram17_checked

def box27768_10_gram13 : Tree 12 := .split 7 0xb264905363724251732153213210 0 5 (107650095001886) box27768_10_gram14 box27768_10_gram15
private theorem box27768_10_gram13_checked : box27768_10_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram13_run box27768_10_gram13_left_eq box27768_10_gram13_right_eq box27768_10_gram14_checked box27768_10_gram15_checked

def box27768_10_gram11 : Tree 12 := .split 1 0x4051 1 2 (40591889804869) box27768_10_gram12 box27768_10_gram13
private theorem box27768_10_gram11_checked : box27768_10_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram11_run box27768_10_gram11_left_eq box27768_10_gram11_right_eq box27768_10_gram12_checked box27768_10_gram13_checked

def box27768_10_gram9 : Tree 12 := .split 7 0x82a773a2a3527642a27132505210 0 5 (97075260746215) box27768_10_gram10 box27768_10_gram11
theorem box27768_10_gram9_checked : box27768_10_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram9_run box27768_10_gram9_left_eq box27768_10_gram9_right_eq box27768_10_gram10_checked box27768_10_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
