module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27739_6_start : Option (Grid 12) := box27739_6_startRows.map Grid.ofRows
private theorem box27739_6_start_eq : (some (angleStart row27739Pattern row27739Cuts (206004498580110, 206373934487043))) = box27739_6_start := by decide +kernel

private def box27739_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_start.bind (run row27739Orientation.signs 16 0x3210705450212150502161a5a184a3957395a785a8b48653a052857184718541))).map Grid.toRows)
private def box27739_6_gram0_run0 : Option (Grid 12) := box27739_6_gram0_run0Rows.map Grid.ofRows
private theorem box27739_6_gram0_run0_eq : (box27739_6_start.bind (run row27739Orientation.signs 16 0x3210705450212150502161a5a184a3957395a785a8b48653a052857184718541)) = box27739_6_gram0_run0 := by decide +kernel

private theorem box27739_6_gram0_run : box27739_6_start.bind (run row27739Orientation.signs 16 0x3210705450212150502161a5a184a3957395a785a8b48653a052857184718541) = box27739_6_gram0_run0 :=
  box27739_6_gram0_run0_eq

private def box27739_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram0_run0 0 0 0 7 (99601173584785) false).map Grid.toRows)
private def box27739_6_gram0_left : Option (Grid 12) := box27739_6_gram0_leftRows.map Grid.ofRows
private theorem box27739_6_gram0_left_eq : splitChild? row27739Orientation.signs box27739_6_gram0_run0 0 0 0 7 (99601173584785) false = box27739_6_gram0_left := by decide +kernel

private def box27739_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram0_run0 0 0 0 7 (99601173584785) true).map Grid.toRows)
private def box27739_6_gram0_right : Option (Grid 12) := box27739_6_gram0_rightRows.map Grid.ofRows
private theorem box27739_6_gram0_right_eq : splitChild? row27739Orientation.signs box27739_6_gram0_run0 0 0 0 7 (99601173584785) true = box27739_6_gram0_right := by decide +kernel

private def box27739_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram0_left.bind (run row27739Orientation.signs 32 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a34021305310521032106597a387a0848073765343715071407170515021327021307310321050747054b08380734071705150213270213080a4a0845074705440713270974097307310))).map Grid.toRows)
private def box27739_6_gram1_run0 : Option (Grid 12) := box27739_6_gram1_run0Rows.map Grid.ofRows
private theorem box27739_6_gram1_run0_eq : (box27739_6_gram0_left.bind (run row27739Orientation.signs 32 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a34021305310521032106597a387a0848073765343715071407170515021327021307310321050747054b08380734071705150213270213080a4a0845074705440713270974097307310)) = box27739_6_gram1_run0 := by decide +kernel

private def box27739_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram1_run0.bind (run row27739Orientation.signs 32 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a3402130531052103210))).map Grid.toRows)
private def box27739_6_gram1_run32 : Option (Grid 12) := box27739_6_gram1_run32Rows.map Grid.ofRows
private theorem box27739_6_gram1_run32_eq : (box27739_6_gram1_run0.bind (run row27739Orientation.signs 32 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a3402130531052103210)) = box27739_6_gram1_run32 := by decide +kernel

private def box27739_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram1_run32.bind (run row27739Orientation.signs 21 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b0))).map Grid.toRows)
private def box27739_6_gram1_run64 : Option (Grid 12) := box27739_6_gram1_run64Rows.map Grid.ofRows
private theorem box27739_6_gram1_run64_eq : (box27739_6_gram1_run32.bind (run row27739Orientation.signs 21 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b0)) = box27739_6_gram1_run64 := by decide +kernel

private theorem box27739_6_gram1_run : box27739_6_gram0_left.bind (run row27739Orientation.signs 85 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a34021305310521032106597a387a0848073765343715071407170515021327021307310321050747054b08380734071705150213270213080a4a0845074705440713270974097307310) = box27739_6_gram1_run64 :=
  run_from_eq row27739Orientation.signs 32 53 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a34021305310521032106597a387a0848073765343715071407170515021327021307310321050747054b08380734071705150213270213080a4a0845074705440713270974097307310 box27739_6_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 21 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a3402130531052103210 box27739_6_gram1_run32_eq (box27739_6_gram1_run64_eq))

def box27739_6_gram1 : Tree 12 := .close 85 0x806282b1b28182718071b1702130321086bab187b2968193b683925360538652b78185718271862198b03270b1702170a8409840b740b340b140813073103210619786a5439580b4b0a46094b08465a3827180717051405150219170a3509740a34021305310521032106597a387a0848073765343715071407170515021327021307310321050747054b08380734071705150213270213080a4a0845074705440713270974097307310
private theorem box27739_6_gram1_checked : box27739_6_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27739_6_gram1_run (by decide +kernel)

private def box27739_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071))).map Grid.toRows)
private def box27739_6_gram2_run0 : Option (Grid 12) := box27739_6_gram2_run0Rows.map Grid.ofRows
private theorem box27739_6_gram2_run0_eq : (box27739_6_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071)) = box27739_6_gram2_run0 := by decide +kernel

private theorem box27739_6_gram2_run : box27739_6_gram0_right.bind (run row27739Orientation.signs 3 0xb38443505071) = box27739_6_gram2_run0 :=
  box27739_6_gram2_run0_eq

private def box27739_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram2_run0 0 0 0 7 (134961663671688) false).map Grid.toRows)
private def box27739_6_gram2_left : Option (Grid 12) := box27739_6_gram2_leftRows.map Grid.ofRows
private theorem box27739_6_gram2_left_eq : splitChild? row27739Orientation.signs box27739_6_gram2_run0 0 0 0 7 (134961663671688) false = box27739_6_gram2_left := by decide +kernel

private def box27739_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram2_run0 0 0 0 7 (134961663671688) true).map Grid.toRows)
private def box27739_6_gram2_right : Option (Grid 12) := box27739_6_gram2_rightRows.map Grid.ofRows
private theorem box27739_6_gram2_right_eq : splitChild? row27739Orientation.signs box27739_6_gram2_run0 0 0 0 7 (134961663671688) true = box27739_6_gram2_right := by decide +kernel

private theorem box27739_6_gram3_run : box27739_6_gram2_left.bind (run row27739Orientation.signs 0 0x0) = box27739_6_gram2_left :=
  run_from_zero row27739Orientation.signs 0 box27739_6_gram2_left

private def box27739_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram2_left 0 0 0 7 (117281418628236) false).map Grid.toRows)
private def box27739_6_gram3_left : Option (Grid 12) := box27739_6_gram3_leftRows.map Grid.ofRows
private theorem box27739_6_gram3_left_eq : splitChild? row27739Orientation.signs box27739_6_gram2_left 0 0 0 7 (117281418628236) false = box27739_6_gram3_left := by decide +kernel

private def box27739_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram2_left 0 0 0 7 (117281418628236) true).map Grid.toRows)
private def box27739_6_gram3_right : Option (Grid 12) := box27739_6_gram3_rightRows.map Grid.ofRows
private theorem box27739_6_gram3_right_eq : splitChild? row27739Orientation.signs box27739_6_gram2_left 0 0 0 7 (117281418628236) true = box27739_6_gram3_right := by decide +kernel

private def box27739_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram3_left.bind (run row27739Orientation.signs 32 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3659381939053b6439143827152715071534121704350b150a84098409740b5409540b340a340213080b4b0a4b084a0845074b083807343714071327097307310))).map Grid.toRows)
private def box27739_6_gram4_run0 : Option (Grid 12) := box27739_6_gram4_run0Rows.map Grid.ofRows
private theorem box27739_6_gram4_run0_eq : (box27739_6_gram3_left.bind (run row27739Orientation.signs 32 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3659381939053b6439143827152715071534121704350b150a84098409740b5409540b340a340213080b4b0a4b084a0845074b083807343714071327097307310)) = box27739_6_gram4_run0 := by decide +kernel

private def box27739_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram4_run0.bind (run row27739Orientation.signs 25 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3))).map Grid.toRows)
private def box27739_6_gram4_run32 : Option (Grid 12) := box27739_6_gram4_run32Rows.map Grid.ofRows
private theorem box27739_6_gram4_run32_eq : (box27739_6_gram4_run0.bind (run row27739Orientation.signs 25 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3)) = box27739_6_gram4_run32 := by decide +kernel

private theorem box27739_6_gram4_run : box27739_6_gram3_left.bind (run row27739Orientation.signs 57 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3659381939053b6439143827152715071534121704350b150a84098409740b5409540b340a340213080b4b0a4b084a0845074b083807343714071327097307310) = box27739_6_gram4_run32 :=
  run_from_eq row27739Orientation.signs 32 25 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3659381939053b6439143827152715071534121704350b150a84098409740b5409540b340a340213080b4b0a4b084a0845074b083807343714071327097307310 box27739_6_gram4_run0_eq (box27739_6_gram4_run32_eq)

def box27739_6_gram4 : Tree 12 := .close 57 0x21b8b296b1a59265a165b184a18465a3b5938193b683925361528271862132509840b5409540531086ba6197a387915465a3659381939053b6439143827152715071534121704350b150a84098409740b5409540b340a340213080b4b0a4b084a0845074b083807343714071327097307310
private theorem box27739_6_gram4_checked : box27739_6_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_6_gram4_run (by decide +kernel)

private def box27739_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram3_right.bind (run row27739Orientation.signs 24 0xb184b19391749740b540b384b08490535341403143509540b08397539053534140319540b38490534371807150717310))).map Grid.toRows)
private def box27739_6_gram5_run0 : Option (Grid 12) := box27739_6_gram5_run0Rows.map Grid.ofRows
private theorem box27739_6_gram5_run0_eq : (box27739_6_gram3_right.bind (run row27739Orientation.signs 24 0xb184b19391749740b540b384b08490535341403143509540b08397539053534140319540b38490534371807150717310)) = box27739_6_gram5_run0 := by decide +kernel

private theorem box27739_6_gram5_run : box27739_6_gram3_right.bind (run row27739Orientation.signs 24 0xb184b19391749740b540b384b08490535341403143509540b08397539053534140319540b38490534371807150717310) = box27739_6_gram5_run0 :=
  box27739_6_gram5_run0_eq

private def box27739_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram5_run0 0 0 0 7 (126121541149962) false).map Grid.toRows)
private def box27739_6_gram5_left : Option (Grid 12) := box27739_6_gram5_leftRows.map Grid.ofRows
private theorem box27739_6_gram5_left_eq : splitChild? row27739Orientation.signs box27739_6_gram5_run0 0 0 0 7 (126121541149962) false = box27739_6_gram5_left := by decide +kernel

private def box27739_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_6_gram5_run0 0 0 0 7 (126121541149962) true).map Grid.toRows)
private def box27739_6_gram5_right : Option (Grid 12) := box27739_6_gram5_rightRows.map Grid.ofRows
private theorem box27739_6_gram5_right_eq : splitChild? row27739Orientation.signs box27739_6_gram5_run0 0 0 0 7 (126121541149962) true = box27739_6_gram5_right := by decide +kernel

private def box27739_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram5_left.bind (run row27739Orientation.signs 22 0x527052a650a660a5a0b4b0a4a284b084a0845074657382738073425360726532537143714071427032707310))).map Grid.toRows)
private def box27739_6_gram6_run0 : Option (Grid 12) := box27739_6_gram6_run0Rows.map Grid.ofRows
private theorem box27739_6_gram6_run0_eq : (box27739_6_gram5_left.bind (run row27739Orientation.signs 22 0x527052a650a660a5a0b4b0a4a284b084a0845074657382738073425360726532537143714071427032707310)) = box27739_6_gram6_run0 := by decide +kernel

private theorem box27739_6_gram6_run : box27739_6_gram5_left.bind (run row27739Orientation.signs 22 0x527052a650a660a5a0b4b0a4a284b084a0845074657382738073425360726532537143714071427032707310) = box27739_6_gram6_run0 :=
  box27739_6_gram6_run0_eq

def box27739_6_gram6 : Tree 12 := .close 22 0x527052a650a660a5a0b4b0a4a284b084a0845074657382738073425360726532537143714071427032707310
private theorem box27739_6_gram6_checked : box27739_6_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27739_6_gram6_run (by decide +kernel)

private def box27739_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram5_right.bind (run row27739Orientation.signs 29 0x65ba6587b5a686a5b6846532867164715341b590954065ba86a561a5b0a4b084a084b6736173807376326532b7814371807150713270b7407310))).map Grid.toRows)
private def box27739_6_gram7_run0 : Option (Grid 12) := box27739_6_gram7_run0Rows.map Grid.ofRows
private theorem box27739_6_gram7_run0_eq : (box27739_6_gram5_right.bind (run row27739Orientation.signs 29 0x65ba6587b5a686a5b6846532867164715341b590954065ba86a561a5b0a4b084a084b6736173807376326532b7814371807150713270b7407310)) = box27739_6_gram7_run0 := by decide +kernel

private theorem box27739_6_gram7_run : box27739_6_gram5_right.bind (run row27739Orientation.signs 29 0x65ba6587b5a686a5b6846532867164715341b590954065ba86a561a5b0a4b084a084b6736173807376326532b7814371807150713270b7407310) = box27739_6_gram7_run0 :=
  box27739_6_gram7_run0_eq

def box27739_6_gram7 : Tree 12 := .close 29 0x65ba6587b5a686a5b6846532867164715341b590954065ba86a561a5b0a4b084a084b6736173807376326532b7814371807150713270b7407310
private theorem box27739_6_gram7_checked : box27739_6_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27739_6_gram7_run (by decide +kernel)

def box27739_6_gram5 : Tree 12 := .split 24 0xb184b19391749740b540b384b08490535341403143509540b08397539053534140319540b38490534371807150717310 0 7 (126121541149962) box27739_6_gram6 box27739_6_gram7
private theorem box27739_6_gram5_checked : box27739_6_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27739_6_gram5_run box27739_6_gram5_left_eq box27739_6_gram5_right_eq box27739_6_gram6_checked box27739_6_gram7_checked

def box27739_6_gram3 : Tree 12 := .split 0 0x0 0 7 (117281418628236) box27739_6_gram4 box27739_6_gram5
private theorem box27739_6_gram3_checked : box27739_6_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27739_6_gram3_run box27739_6_gram3_left_eq box27739_6_gram3_right_eq box27739_6_gram4_checked box27739_6_gram5_checked

private def box27739_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_6_gram2_right.bind (run row27739Orientation.signs 15 0x65bab69565325341b590435032509540b084b08390534371807150714071))).map Grid.toRows)
private def box27739_6_gram8_run0 : Option (Grid 12) := box27739_6_gram8_run0Rows.map Grid.ofRows
private theorem box27739_6_gram8_run0_eq : (box27739_6_gram2_right.bind (run row27739Orientation.signs 15 0x65bab69565325341b590435032509540b084b08390534371807150714071)) = box27739_6_gram8_run0 := by decide +kernel

private theorem box27739_6_gram8_run : box27739_6_gram2_right.bind (run row27739Orientation.signs 15 0x65bab69565325341b590435032509540b084b08390534371807150714071) = box27739_6_gram8_run0 :=
  box27739_6_gram8_run0_eq

def box27739_6_gram8 : Tree 12 := .close 15 0x65bab69565325341b590435032509540b084b08390534371807150714071
private theorem box27739_6_gram8_checked : box27739_6_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27739_6_gram8_run (by decide +kernel)

def box27739_6_gram2 : Tree 12 := .split 3 0xb38443505071 0 7 (134961663671688) box27739_6_gram3 box27739_6_gram8
private theorem box27739_6_gram2_checked : box27739_6_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_6_gram2_run box27739_6_gram2_left_eq box27739_6_gram2_right_eq box27739_6_gram3_checked box27739_6_gram8_checked

def box27739_6_gram0 : Tree 12 := .split 16 0x3210705450212150502161a5a184a3957395a785a8b48653a052857184718541 0 7 (99601173584785) box27739_6_gram1 box27739_6_gram2
private theorem box27739_6_gram0_checked : box27739_6_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_6_start = true :=
  Tree.checkToFrom_split_eq box27739_6_gram0_run box27739_6_gram0_left_eq box27739_6_gram0_right_eq box27739_6_gram1_checked box27739_6_gram2_checked

def box27739_6 : CoherenceTree 12 := .box box27739_6_gram0

theorem box27739_6_checked : box27739_6.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27739_6_gram0)
    box27739_6_start_eq box27739_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
