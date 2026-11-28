module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box10.Bounds

/-! # Gram checks for row 30300 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram50_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_10_gram64_run0 : Option (Grid 12) := box30300_10_gram64_run0Rows.map Grid.ofRows
private theorem box30300_10_gram64_run0_eq : (box30300_10_gram50_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_10_gram64_run0 := by decide +kernel

private theorem box30300_10_gram64_run : box30300_10_gram50_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_10_gram64_run0 :=
  box30300_10_gram64_run0_eq

private def box30300_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram64_run0 0 0 4 5 (102957609001369) false).map Grid.toRows)
private def box30300_10_gram64_left : Option (Grid 12) := box30300_10_gram64_leftRows.map Grid.ofRows
private theorem box30300_10_gram64_left_eq : splitChild? row30300Orientation.signs box30300_10_gram64_run0 0 0 4 5 (102957609001369) false = box30300_10_gram64_left := by decide +kernel

private def box30300_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram64_run0 0 0 4 5 (102957609001369) true).map Grid.toRows)
private def box30300_10_gram64_right : Option (Grid 12) := box30300_10_gram64_rightRows.map Grid.ofRows
private theorem box30300_10_gram64_right_eq : splitChild? row30300Orientation.signs box30300_10_gram64_run0 0 0 4 5 (102957609001369) true = box30300_10_gram64_right := by decide +kernel

private def box30300_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram64_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_10_gram65_run0 : Option (Grid 12) := box30300_10_gram65_run0Rows.map Grid.ofRows
private theorem box30300_10_gram65_run0_eq : (box30300_10_gram64_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_10_gram65_run0 := by decide +kernel

private theorem box30300_10_gram65_run : box30300_10_gram64_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_10_gram65_run0 :=
  box30300_10_gram65_run0_eq

private def box30300_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram65_run0 0 0 5 6 (96199646844170) false).map Grid.toRows)
private def box30300_10_gram65_left : Option (Grid 12) := box30300_10_gram65_leftRows.map Grid.ofRows
private theorem box30300_10_gram65_left_eq : splitChild? row30300Orientation.signs box30300_10_gram65_run0 0 0 5 6 (96199646844170) false = box30300_10_gram65_left := by decide +kernel

private def box30300_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram65_run0 0 0 5 6 (96199646844170) true).map Grid.toRows)
private def box30300_10_gram65_right : Option (Grid 12) := box30300_10_gram65_rightRows.map Grid.ofRows
private theorem box30300_10_gram65_right_eq : splitChild? row30300Orientation.signs box30300_10_gram65_run0 0 0 5 6 (96199646844170) true = box30300_10_gram65_right := by decide +kernel

private def box30300_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram65_left.bind (run row30300Orientation.signs 1 0x7465))).map Grid.toRows)
private def box30300_10_gram66_run0 : Option (Grid 12) := box30300_10_gram66_run0Rows.map Grid.ofRows
private theorem box30300_10_gram66_run0_eq : (box30300_10_gram65_left.bind (run row30300Orientation.signs 1 0x7465)) = box30300_10_gram66_run0 := by decide +kernel

private theorem box30300_10_gram66_run : box30300_10_gram65_left.bind (run row30300Orientation.signs 1 0x7465) = box30300_10_gram66_run0 :=
  box30300_10_gram66_run0_eq

private def box30300_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram66_run0 0 0 4 5 (97346759705860) false).map Grid.toRows)
private def box30300_10_gram66_left : Option (Grid 12) := box30300_10_gram66_leftRows.map Grid.ofRows
private theorem box30300_10_gram66_left_eq : splitChild? row30300Orientation.signs box30300_10_gram66_run0 0 0 4 5 (97346759705860) false = box30300_10_gram66_left := by decide +kernel

private def box30300_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram66_run0 0 0 4 5 (97346759705860) true).map Grid.toRows)
private def box30300_10_gram66_right : Option (Grid 12) := box30300_10_gram66_rightRows.map Grid.ofRows
private theorem box30300_10_gram66_right_eq : splitChild? row30300Orientation.signs box30300_10_gram66_run0 0 0 4 5 (97346759705860) true = box30300_10_gram66_right := by decide +kernel

private def box30300_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram66_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362321063a874a53165a361536175ba53a85398a195a954a25492548154ba61a36193613120b598a98693868195a685826542652165b19461949864856496549154))).map Grid.toRows)
private def box30300_10_gram67_run0 : Option (Grid 12) := box30300_10_gram67_run0Rows.map Grid.ofRows
private theorem box30300_10_gram67_run0_eq : (box30300_10_gram66_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362321063a874a53165a361536175ba53a85398a195a954a25492548154ba61a36193613120b598a98693868195a685826542652165b19461949864856496549154)) = box30300_10_gram67_run0 := by decide +kernel

private def box30300_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram67_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362))).map Grid.toRows)
private def box30300_10_gram67_run32 : Option (Grid 12) := box30300_10_gram67_run32Rows.map Grid.ofRows
private theorem box30300_10_gram67_run32_eq : (box30300_10_gram67_run0.bind (run row30300Orientation.signs 20 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362)) = box30300_10_gram67_run32 := by decide +kernel

private theorem box30300_10_gram67_run : box30300_10_gram66_left.bind (run row30300Orientation.signs 52 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362321063a874a53165a361536175ba53a85398a195a954a25492548154ba61a36193613120b598a98693868195a685826542652165b19461949864856496549154) = box30300_10_gram67_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362321063a874a53165a361536175ba53a85398a195a954a25492548154ba61a36193613120b598a98693868195a685826542652165b19461949864856496549154 box30300_10_gram67_run0_eq (box30300_10_gram67_run32_eq)

def box30300_10_gram67 : Tree 12 := .close 52 0x32103298319893b7b3a7b385a36553629732321063a893b7b3a797b5b385a365316572a493825362321063a874a53165a361536175ba53a85398a195a954a25492548154ba61a36193613120b598a98693868195a685826542652165b19461949864856496549154
private theorem box30300_10_gram67_checked : box30300_10_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram67_run (by decide +kernel)

private def box30300_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram66_right.bind (run row30300Orientation.signs 32 0xa6b1ba61a36171a5a195746575a4a954a94275ba53987465a265426575a4b594b194a6b1ba61936196514251312093b8b46574652165b1949864a654965491546154))).map Grid.toRows)
private def box30300_10_gram68_run0 : Option (Grid 12) := box30300_10_gram68_run0Rows.map Grid.ofRows
private theorem box30300_10_gram68_run0_eq : (box30300_10_gram66_right.bind (run row30300Orientation.signs 32 0xa6b1ba61a36171a5a195746575a4a954a94275ba53987465a265426575a4b594b194a6b1ba61936196514251312093b8b46574652165b1949864a654965491546154)) = box30300_10_gram68_run0 := by decide +kernel

private def box30300_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram68_run0.bind (run row30300Orientation.signs 1 0xa6b1))).map Grid.toRows)
private def box30300_10_gram68_run32 : Option (Grid 12) := box30300_10_gram68_run32Rows.map Grid.ofRows
private theorem box30300_10_gram68_run32_eq : (box30300_10_gram68_run0.bind (run row30300Orientation.signs 1 0xa6b1)) = box30300_10_gram68_run32 := by decide +kernel

private theorem box30300_10_gram68_run : box30300_10_gram66_right.bind (run row30300Orientation.signs 33 0xa6b1ba61a36171a5a195746575a4a954a94275ba53987465a265426575a4b594b194a6b1ba61936196514251312093b8b46574652165b1949864a654965491546154) = box30300_10_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0xa6b1ba61a36171a5a195746575a4a954a94275ba53987465a265426575a4b594b194a6b1ba61936196514251312093b8b46574652165b1949864a654965491546154 box30300_10_gram68_run0_eq (box30300_10_gram68_run32_eq)

private def box30300_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram68_run32 0 0 5 6 (91071509131318) false).map Grid.toRows)
private def box30300_10_gram68_left : Option (Grid 12) := box30300_10_gram68_leftRows.map Grid.ofRows
private theorem box30300_10_gram68_left_eq : splitChild? row30300Orientation.signs box30300_10_gram68_run32 0 0 5 6 (91071509131318) false = box30300_10_gram68_left := by decide +kernel

private def box30300_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram68_run32 0 0 5 6 (91071509131318) true).map Grid.toRows)
private def box30300_10_gram68_right : Option (Grid 12) := box30300_10_gram68_rightRows.map Grid.ofRows
private theorem box30300_10_gram68_right_eq : splitChild? row30300Orientation.signs box30300_10_gram68_run32 0 0 5 6 (91071509131318) true = box30300_10_gram68_right := by decide +kernel

private def box30300_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram68_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b38575a492548154a3615361312075ba53a8b59831a6a1958195a985a68574658265426521656194986485649654))).map Grid.toRows)
private def box30300_10_gram69_run0 : Option (Grid 12) := box30300_10_gram69_run0Rows.map Grid.ofRows
private theorem box30300_10_gram69_run0_eq : (box30300_10_gram68_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b38575a492548154a3615361312075ba53a8b59831a6a1958195a985a68574658265426521656194986485649654)) = box30300_10_gram69_run0 := by decide +kernel

private theorem box30300_10_gram69_run : box30300_10_gram68_left.bind (run row30300Orientation.signs 29 0x32103298319893b7b3a797b5b38575a492548154a3615361312075ba53a8b59831a6a1958195a985a68574658265426521656194986485649654) = box30300_10_gram69_run0 :=
  box30300_10_gram69_run0_eq

def box30300_10_gram69 : Tree 12 := .close 29 0x32103298319893b7b3a797b5b38575a492548154a3615361312075ba53a8b59831a6a1958195a985a68574658265426521656194986485649654
private theorem box30300_10_gram69_checked : box30300_10_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram69_run (by decide +kernel)

private def box30300_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram68_right.bind (run row30300Orientation.signs 32 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b385316575a472a4b194925481546052504276a193615361905140515021312075ba63a853a8b5988195b865b465746582654265b165216575a498648564a65496546154))).map Grid.toRows)
private def box30300_10_gram70_run0 : Option (Grid 12) := box30300_10_gram70_run0Rows.map Grid.ofRows
private theorem box30300_10_gram70_run0_eq : (box30300_10_gram68_right.bind (run row30300Orientation.signs 32 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b385316575a472a4b194925481546052504276a193615361905140515021312075ba63a853a8b5988195b865b465746582654265b165216575a498648564a65496546154)) = box30300_10_gram70_run0 := by decide +kernel

private def box30300_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram70_run0.bind (run row30300Orientation.signs 19 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b3853165))).map Grid.toRows)
private def box30300_10_gram70_run32 : Option (Grid 12) := box30300_10_gram70_run32Rows.map Grid.ofRows
private theorem box30300_10_gram70_run32_eq : (box30300_10_gram70_run0.bind (run row30300Orientation.signs 19 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b3853165)) = box30300_10_gram70_run32 := by decide +kernel

private theorem box30300_10_gram70_run : box30300_10_gram68_right.bind (run row30300Orientation.signs 51 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b385316575a472a4b194925481546052504276a193615361905140515021312075ba63a853a8b5988195b865b465746582654265b165216575a498648564a65496546154) = box30300_10_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 19 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b385316575a472a4b194925481546052504276a193615361905140515021312075ba63a853a8b5988195b865b465746582654265b165216575a498648564a65496546154 box30300_10_gram70_run0_eq (box30300_10_gram70_run32_eq)

def box30300_10_gram70 : Tree 12 := .close 51 0x63b7b3857693976393825362973276b1713032105398319893b77096b37697b571a5b385316575a472a4b194925481546052504276a193615361905140515021312075ba63a853a8b5988195b865b465746582654265b165216575a498648564a65496546154
private theorem box30300_10_gram70_checked : box30300_10_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram70_run (by decide +kernel)

def box30300_10_gram68 : Tree 12 := .split 33 0xa6b1ba61a36171a5a195746575a4a954a94275ba53987465a265426575a4b594b194a6b1ba61936196514251312093b8b46574652165b1949864a654965491546154 5 6 (91071509131318) box30300_10_gram69 box30300_10_gram70
private theorem box30300_10_gram68_checked : box30300_10_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram68_run box30300_10_gram68_left_eq box30300_10_gram68_right_eq box30300_10_gram69_checked box30300_10_gram70_checked

def box30300_10_gram66 : Tree 12 := .split 1 0x7465 4 5 (97346759705860) box30300_10_gram67 box30300_10_gram68
private theorem box30300_10_gram66_checked : box30300_10_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram66_run box30300_10_gram66_left_eq box30300_10_gram66_right_eq box30300_10_gram67_checked box30300_10_gram68_checked

private def box30300_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram65_right.bind (run row30300Orientation.signs 21 0x75baa9427465a2659254a6b142b6b265b594b194b86493b68196b286b4658265b165ba648564a6549654))).map Grid.toRows)
private def box30300_10_gram71_run0 : Option (Grid 12) := box30300_10_gram71_run0Rows.map Grid.ofRows
private theorem box30300_10_gram71_run0_eq : (box30300_10_gram65_right.bind (run row30300Orientation.signs 21 0x75baa9427465a2659254a6b142b6b265b594b194b86493b68196b286b4658265b165ba648564a6549654)) = box30300_10_gram71_run0 := by decide +kernel

private theorem box30300_10_gram71_run : box30300_10_gram65_right.bind (run row30300Orientation.signs 21 0x75baa9427465a2659254a6b142b6b265b594b194b86493b68196b286b4658265b165ba648564a6549654) = box30300_10_gram71_run0 :=
  box30300_10_gram71_run0_eq

private def box30300_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram71_run0 0 0 4 5 (97346759705860) false).map Grid.toRows)
private def box30300_10_gram71_left : Option (Grid 12) := box30300_10_gram71_leftRows.map Grid.ofRows
private theorem box30300_10_gram71_left_eq : splitChild? row30300Orientation.signs box30300_10_gram71_run0 0 0 4 5 (97346759705860) false = box30300_10_gram71_left := by decide +kernel

private def box30300_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram71_run0 0 0 4 5 (97346759705860) true).map Grid.toRows)
private def box30300_10_gram71_right : Option (Grid 12) := box30300_10_gram71_rightRows.map Grid.ofRows
private theorem box30300_10_gram71_right_eq : splitChild? row30300Orientation.signs box30300_10_gram71_run0 0 0 4 5 (97346759705860) true = box30300_10_gram71_right := by decide +kernel

private def box30300_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram71_left.bind (run row30300Orientation.signs 32 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5746575a4746575a476a1b361a36163a871a5746575a4a36175baa6b1ba61312096b87465216575a4618498548154a195746575a4b594b1948564a95496549154))).map Grid.toRows)
private def box30300_10_gram72_run0 : Option (Grid 12) := box30300_10_gram72_run0Rows.map Grid.ofRows
private theorem box30300_10_gram72_run0_eq : (box30300_10_gram71_left.bind (run row30300Orientation.signs 32 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5746575a4746575a476a1b361a36163a871a5746575a4a36175baa6b1ba61312096b87465216575a4618498548154a195746575a4b594b1948564a95496549154)) = box30300_10_gram72_run0 := by decide +kernel

private def box30300_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram72_run0.bind (run row30300Orientation.signs 32 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5))).map Grid.toRows)
private def box30300_10_gram72_run32 : Option (Grid 12) := box30300_10_gram72_run32Rows.map Grid.ofRows
private theorem box30300_10_gram72_run32_eq : (box30300_10_gram72_run0.bind (run row30300Orientation.signs 32 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5)) = box30300_10_gram72_run32 := by decide +kernel

private def box30300_10_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram72_run32.bind (run row30300Orientation.signs 10 0x63a893b7b37697b5746575a4b361a36163a83196))).map Grid.toRows)
private def box30300_10_gram72_run64 : Option (Grid 12) := box30300_10_gram72_run64Rows.map Grid.ofRows
private theorem box30300_10_gram72_run64_eq : (box30300_10_gram72_run32.bind (run row30300Orientation.signs 10 0x63a893b7b37697b5746575a4b361a36163a83196)) = box30300_10_gram72_run64 := by decide +kernel

private theorem box30300_10_gram72_run : box30300_10_gram71_left.bind (run row30300Orientation.signs 74 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5746575a4746575a476a1b361a36163a871a5746575a4a36175baa6b1ba61312096b87465216575a4618498548154a195746575a4b594b1948564a95496549154) = box30300_10_gram72_run64 :=
  run_from_eq row30300Orientation.signs 32 42 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5746575a4746575a476a1b361a36163a871a5746575a4a36175baa6b1ba61312096b87465216575a4618498548154a195746575a4b594b1948564a95496549154 box30300_10_gram72_run0_eq (run_from_eq row30300Orientation.signs 32 10 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5 box30300_10_gram72_run32_eq (box30300_10_gram72_run64_eq))

private def box30300_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram72_run64 0 0 5 6 (101327784557021) false).map Grid.toRows)
private def box30300_10_gram72_left : Option (Grid 12) := box30300_10_gram72_leftRows.map Grid.ofRows
private theorem box30300_10_gram72_left_eq : splitChild? row30300Orientation.signs box30300_10_gram72_run64 0 0 5 6 (101327784557021) false = box30300_10_gram72_left := by decide +kernel

private def box30300_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram72_run64 0 0 5 6 (101327784557021) true).map Grid.toRows)
private def box30300_10_gram72_right : Option (Grid 12) := box30300_10_gram72_rightRows.map Grid.ofRows
private theorem box30300_10_gram72_right_eq : splitChild? row30300Orientation.signs box30300_10_gram72_run64 0 0 5 6 (101327784557021) true = box30300_10_gram72_right := by decide +kernel

private def box30300_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram72_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a8319893b7b37697b5b38572a49254815453626052504276a1a3619361405150213120321074b953a8b5988265426521659864856496546154))).map Grid.toRows)
private def box30300_10_gram73_run0 : Option (Grid 12) := box30300_10_gram73_run0Rows.map Grid.ofRows
private theorem box30300_10_gram73_run0_eq : (box30300_10_gram72_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a3655362973293613160321063a8319893b7b37697b5b38572a49254815453626052504276a1a3619361405150213120321074b953a8b5988265426521659864856496546154)) = box30300_10_gram73_run0 := by decide +kernel

private def box30300_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram73_run0.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7b385a36553629732))).map Grid.toRows)
private def box30300_10_gram73_run32 : Option (Grid 12) := box30300_10_gram73_run32Rows.map Grid.ofRows
private theorem box30300_10_gram73_run32_eq : (box30300_10_gram73_run0.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7b385a36553629732)) = box30300_10_gram73_run32 := by decide +kernel

private theorem box30300_10_gram73_run : box30300_10_gram72_left.bind (run row30300Orientation.signs 41 0x32103298319893b7b3a7b385a3655362973293613160321063a8319893b7b37697b5b38572a49254815453626052504276a1a3619361405150213120321074b953a8b5988265426521659864856496546154) = box30300_10_gram73_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x32103298319893b7b3a7b385a3655362973293613160321063a8319893b7b37697b5b38572a49254815453626052504276a1a3619361405150213120321074b953a8b5988265426521659864856496546154 box30300_10_gram73_run0_eq (box30300_10_gram73_run32_eq)

def box30300_10_gram73 : Tree 12 := .close 41 0x32103298319893b7b3a7b385a3655362973293613160321063a8319893b7b37697b5b38572a49254815453626052504276a1a3619361405150213120321074b953a8b5988265426521659864856496546154
private theorem box30300_10_gram73_checked : box30300_10_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram73_run (by decide +kernel)

private def box30300_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram72_right.bind (run row30300Orientation.signs 32 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063536260525342a6b176a1ba6193619061905150213160321075ba96b863a842b63196b586b865b4657465b2658265b165216575a498648564a654965460525061))).map Grid.toRows)
private def box30300_10_gram74_run0 : Option (Grid 12) := box30300_10_gram74_run0Rows.map Grid.ofRows
private theorem box30300_10_gram74_run0_eq : (box30300_10_gram72_right.bind (run row30300Orientation.signs 32 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063536260525342a6b176a1ba6193619061905150213160321075ba96b863a842b63196b586b865b4657465b2658265b165216575a498648564a654965460525061)) = box30300_10_gram74_run0 := by decide +kernel

private def box30300_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram74_run0.bind (run row30300Orientation.signs 32 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063))).map Grid.toRows)
private def box30300_10_gram74_run32 : Option (Grid 12) := box30300_10_gram74_run32Rows.map Grid.ofRows
private theorem box30300_10_gram74_run32_eq : (box30300_10_gram74_run0.bind (run row30300Orientation.signs 32 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063)) = box30300_10_gram74_run32 := by decide +kernel

private def box30300_10_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram74_run32.bind (run row30300Orientation.signs 4 0x4395438585949864))).map Grid.toRows)
private def box30300_10_gram74_run64 : Option (Grid 12) := box30300_10_gram74_run64Rows.map Grid.ofRows
private theorem box30300_10_gram74_run64_eq : (box30300_10_gram74_run32.bind (run row30300Orientation.signs 4 0x4395438585949864)) = box30300_10_gram74_run64 := by decide +kernel

private theorem box30300_10_gram74_run : box30300_10_gram72_right.bind (run row30300Orientation.signs 68 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063536260525342a6b176a1ba6193619061905150213160321075ba96b863a842b63196b586b865b4657465b2658265b165216575a498648564a654965460525061) = box30300_10_gram74_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063536260525342a6b176a1ba6193619061905150213160321075ba96b863a842b63196b586b865b4657465b2658265b165216575a498648564a654965460525061 box30300_10_gram74_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063 box30300_10_gram74_run32_eq (box30300_10_gram74_run64_eq))

def box30300_10_gram74 : Tree 12 := .close 68 0x439543858594986498739763875396534392536276b1936171303120321075ba87b963a853983298319893b77096b37697b571a5b385216575a4b594b19461849854925481547063536260525342a6b176a1ba6193619061905150213160321075ba96b863a842b63196b586b865b4657465b2658265b165216575a498648564a654965460525061
private theorem box30300_10_gram74_checked : box30300_10_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram74_run (by decide +kernel)

def box30300_10_gram72 : Tree 12 := .split 74 0x63a893b7b37697b5746575a4b361a36163a83196746575a4a36163a893b73196b37697b5746575a4b361a36163a893b73196746575a4b361a36163a893b73196b37697b5746575a4b361a36163a893b7b37697b5746575a4746575a476a1b361a36163a871a5746575a4a36175baa6b1ba61312096b87465216575a4618498548154a195746575a4b594b1948564a95496549154 5 6 (101327784557021) box30300_10_gram73 box30300_10_gram74
private theorem box30300_10_gram72_checked : box30300_10_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram72_run box30300_10_gram72_left_eq box30300_10_gram72_right_eq box30300_10_gram73_checked box30300_10_gram74_checked

private def box30300_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram71_right.bind (run row30300Orientation.signs 32 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361a361936190619051312075ba96b863a842b6a37671a5a195ba65b865b4657465b2658265216575a4b594b194618498648564a954a65496549154815460525042))).map Grid.toRows)
private def box30300_10_gram75_run0 : Option (Grid 12) := box30300_10_gram75_run0Rows.map Grid.ofRows
private theorem box30300_10_gram75_run0_eq : (box30300_10_gram71_right.bind (run row30300Orientation.signs 32 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361a361936190619051312075ba96b863a842b6a37671a5a195ba65b865b4657465b2658265216575a4b594b194618498648564a954a65496549154815460525042)) = box30300_10_gram75_run0 := by decide +kernel

private def box30300_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram75_run0.bind (run row30300Orientation.signs 32 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361))).map Grid.toRows)
private def box30300_10_gram75_run32 : Option (Grid 12) := box30300_10_gram75_run32Rows.map Grid.ofRows
private theorem box30300_10_gram75_run32_eq : (box30300_10_gram75_run0.bind (run row30300Orientation.signs 32 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361)) = box30300_10_gram75_run32 := by decide +kernel

private def box30300_10_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram75_run32.bind (run row30300Orientation.signs 10 0x632121303120321063a83298319893b73196b376))).map Grid.toRows)
private def box30300_10_gram75_run64 : Option (Grid 12) := box30300_10_gram75_run64Rows.map Grid.ofRows
private theorem box30300_10_gram75_run64_eq : (box30300_10_gram75_run32.bind (run row30300Orientation.signs 10 0x632121303120321063a83298319893b73196b376)) = box30300_10_gram75_run64 := by decide +kernel

private theorem box30300_10_gram75_run : box30300_10_gram71_right.bind (run row30300Orientation.signs 74 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361a361936190619051312075ba96b863a842b6a37671a5a195ba65b865b4657465b2658265216575a4b594b194618498648564a954a65496549154815460525042) = box30300_10_gram75_run64 :=
  run_from_eq row30300Orientation.signs 32 42 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361a361936190619051312075ba96b863a842b6a37671a5a195ba65b865b4657465b2658265216575a4b594b194618498648564a954a65496549154815460525042 box30300_10_gram75_run0_eq (run_from_eq row30300Orientation.signs 32 10 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361 box30300_10_gram75_run32_eq (box30300_10_gram75_run64_eq))

def box30300_10_gram75 : Tree 12 := .close 74 0x632121303120321063a83298319893b73196b376b3859254976353625342a6b176a1a36193613290316096b863a893b742b6b37697b571a5b265216575a4b594b194618498549254815460525042a6b176a1b361a361936190619051312075ba96b863a842b6a37671a5a195ba65b865b4657465b2658265216575a4b594b194618498648564a954a65496549154815460525042
private theorem box30300_10_gram75_checked : box30300_10_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram75_run (by decide +kernel)

def box30300_10_gram71 : Tree 12 := .split 21 0x75baa9427465a2659254a6b142b6b265b594b194b86493b68196b286b4658265b165ba648564a6549654 4 5 (97346759705860) box30300_10_gram72 box30300_10_gram75
private theorem box30300_10_gram71_checked : box30300_10_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram71_run box30300_10_gram71_left_eq box30300_10_gram71_right_eq box30300_10_gram72_checked box30300_10_gram75_checked

def box30300_10_gram65 : Tree 12 := .split 2 0x21949154 5 6 (96199646844170) box30300_10_gram66 box30300_10_gram71
private theorem box30300_10_gram65_checked : box30300_10_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram65_run box30300_10_gram65_left_eq box30300_10_gram65_right_eq box30300_10_gram66_checked box30300_10_gram71_checked

private def box30300_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram64_right.bind (run row30300Orientation.signs 19 0x93b8b594b1946184a6b18196b285b4658265b19421949864b5648564a6549654a25491548154))).map Grid.toRows)
private def box30300_10_gram76_run0 : Option (Grid 12) := box30300_10_gram76_run0Rows.map Grid.ofRows
private theorem box30300_10_gram76_run0_eq : (box30300_10_gram64_right.bind (run row30300Orientation.signs 19 0x93b8b594b1946184a6b18196b285b4658265b19421949864b5648564a6549654a25491548154)) = box30300_10_gram76_run0 := by decide +kernel

private theorem box30300_10_gram76_run : box30300_10_gram64_right.bind (run row30300Orientation.signs 19 0x93b8b594b1946184a6b18196b285b4658265b19421949864b5648564a6549654a25491548154) = box30300_10_gram76_run0 :=
  box30300_10_gram76_run0_eq

private def box30300_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram76_run0 0 0 5 6 (96199646844170) false).map Grid.toRows)
private def box30300_10_gram76_left : Option (Grid 12) := box30300_10_gram76_leftRows.map Grid.ofRows
private theorem box30300_10_gram76_left_eq : splitChild? row30300Orientation.signs box30300_10_gram76_run0 0 0 5 6 (96199646844170) false = box30300_10_gram76_left := by decide +kernel

private def box30300_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram76_run0 0 0 5 6 (96199646844170) true).map Grid.toRows)
private def box30300_10_gram76_right : Option (Grid 12) := box30300_10_gram76_rightRows.map Grid.ofRows
private theorem box30300_10_gram76_right_eq : splitChild? row30300Orientation.signs box30300_10_gram76_run0 0 0 5 6 (96199646844170) true = box30300_10_gram76_right := by decide +kernel

private def box30300_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram76_left.bind (run row30300Orientation.signs 32 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8746575a4a36163a8a1b5746575a4a6b1ba61a961a36175ba63a8a1b5746575a4a6b1ba61a361312096b8a1b57465216575a4618498548154ba617465b1658564))).map Grid.toRows)
private def box30300_10_gram77_run0 : Option (Grid 12) := box30300_10_gram77_run0Rows.map Grid.ofRows
private theorem box30300_10_gram77_run0_eq : (box30300_10_gram76_left.bind (run row30300Orientation.signs 32 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8746575a4a36163a8a1b5746575a4a6b1ba61a961a36175ba63a8a1b5746575a4a6b1ba61a361312096b8a1b57465216575a4618498548154ba617465b1658564)) = box30300_10_gram77_run0 := by decide +kernel

private def box30300_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram77_run0.bind (run row30300Orientation.signs 25 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8))).map Grid.toRows)
private def box30300_10_gram77_run32 : Option (Grid 12) := box30300_10_gram77_run32Rows.map Grid.ofRows
private theorem box30300_10_gram77_run32_eq : (box30300_10_gram77_run0.bind (run row30300Orientation.signs 25 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8)) = box30300_10_gram77_run32 := by decide +kernel

private theorem box30300_10_gram77_run : box30300_10_gram76_left.bind (run row30300Orientation.signs 57 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8746575a4a36163a8a1b5746575a4a6b1ba61a961a36175ba63a8a1b5746575a4a6b1ba61a361312096b8a1b57465216575a4618498548154ba617465b1658564) = box30300_10_gram77_run32 :=
  run_from_eq row30300Orientation.signs 32 25 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8746575a4a36163a8a1b5746575a4a6b1ba61a961a36175ba63a8a1b5746575a4a6b1ba61a361312096b8a1b57465216575a4618498548154ba617465b1658564 box30300_10_gram77_run0_eq (box30300_10_gram77_run32_eq)

private def box30300_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram77_run32 0 0 4 5 (108568458296878) false).map Grid.toRows)
private def box30300_10_gram77_left : Option (Grid 12) := box30300_10_gram77_leftRows.map Grid.ofRows
private theorem box30300_10_gram77_left_eq : splitChild? row30300Orientation.signs box30300_10_gram77_run32 0 0 4 5 (108568458296878) false = box30300_10_gram77_left := by decide +kernel

private def box30300_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_10_gram77_run32 0 0 4 5 (108568458296878) true).map Grid.toRows)
private def box30300_10_gram77_right : Option (Grid 12) := box30300_10_gram77_rightRows.map Grid.ofRows
private theorem box30300_10_gram77_right_eq : splitChild? row30300Orientation.signs box30300_10_gram77_run32 0 0 4 5 (108568458296878) true = box30300_10_gram77_right := by decide +kernel

private def box30300_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram77_left.bind (run row30300Orientation.signs 32 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761a3615361a941312075ba74b996b8539893b772b642b6b37697b576a571a5a195b865b265216575a471a4b594b19461848564a9549854965491548154b3619361))).map Grid.toRows)
private def box30300_10_gram78_run0 : Option (Grid 12) := box30300_10_gram78_run0Rows.map Grid.ofRows
private theorem box30300_10_gram78_run0_eq : (box30300_10_gram77_left.bind (run row30300Orientation.signs 32 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761a3615361a941312075ba74b996b8539893b772b642b6b37697b576a571a5a195b865b265216575a471a4b594b19461848564a9549854965491548154b3619361)) = box30300_10_gram78_run0 := by decide +kernel

private def box30300_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram78_run0.bind (run row30300Orientation.signs 32 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761))).map Grid.toRows)
private def box30300_10_gram78_run32 : Option (Grid 12) := box30300_10_gram78_run32Rows.map Grid.ofRows
private theorem box30300_10_gram78_run32_eq : (box30300_10_gram78_run0.bind (run row30300Orientation.signs 32 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761)) = box30300_10_gram78_run32 := by decide +kernel

private def box30300_10_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram78_run32.bind (run row30300Orientation.signs 4 0x9365968498649853))).map Grid.toRows)
private def box30300_10_gram78_run64 : Option (Grid 12) := box30300_10_gram78_run64Rows.map Grid.ofRows
private theorem box30300_10_gram78_run64_eq : (box30300_10_gram78_run32.bind (run row30300Orientation.signs 4 0x9365968498649853)) = box30300_10_gram78_run64 := by decide +kernel

private theorem box30300_10_gram78_run : box30300_10_gram77_left.bind (run row30300Orientation.signs 68 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761a3615361a941312075ba74b996b8539893b772b642b6b37697b576a571a5a195b865b265216575a471a4b594b19461848564a9549854965491548154b3619361) = box30300_10_gram78_run64 :=
  run_from_eq row30300Orientation.signs 32 36 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761a3615361a941312075ba74b996b8539893b772b642b6b37697b576a571a5a195b865b265216575a471a4b594b19461848564a9549854965491548154b3619361 box30300_10_gram78_run0_eq (run_from_eq row30300Orientation.signs 32 4 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761 box30300_10_gram78_run32_eq (box30300_10_gram78_run64_eq))

def box30300_10_gram78 : Tree 12 := .close 68 0x936596849864985396535362936132105398319893b7b3769763973276a1b36193613120321063a893b73196b37671a5a195b385216572a461849854925481545342a6b176a19761a3615361a941312075ba74b996b8539893b772b642b6b37697b576a571a5a195b865b265216575a471a4b594b19461848564a9549854965491548154b3619361
private theorem box30300_10_gram78_checked : box30300_10_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box30300_10_gram78_run (by decide +kernel)

private def box30300_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram77_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3855342973276a1936153613120321063a8b598539893b772b642b681963196b376a376a1b576a572a5719596859285b2658265216575a4b594b194618485649854a6549654a254915481549361))).map Grid.toRows)
private def box30300_10_gram79_run0 : Option (Grid 12) := box30300_10_gram79_run0Rows.map Grid.ofRows
private theorem box30300_10_gram79_run0_eq : (box30300_10_gram77_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b376b3855342973276a1936153613120321063a8b598539893b772b642b681963196b376a376a1b576a572a5719596859285b2658265216575a4b594b194618485649854a6549654a254915481549361)) = box30300_10_gram79_run0 := by decide +kernel

private def box30300_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram79_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b376b3855342973276a1936153613120))).map Grid.toRows)
private def box30300_10_gram79_run32 : Option (Grid 12) := box30300_10_gram79_run32Rows.map Grid.ofRows
private theorem box30300_10_gram79_run32_eq : (box30300_10_gram79_run0.bind (run row30300Orientation.signs 12 0x32103298319893b7b376b3855342973276a1936153613120)) = box30300_10_gram79_run32 := by decide +kernel

private theorem box30300_10_gram79_run : box30300_10_gram77_right.bind (run row30300Orientation.signs 44 0x32103298319893b7b376b3855342973276a1936153613120321063a8b598539893b772b642b681963196b376a376a1b576a572a5719596859285b2658265216575a4b594b194618485649854a6549654a254915481549361) = box30300_10_gram79_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x32103298319893b7b376b3855342973276a1936153613120321063a8b598539893b772b642b681963196b376a376a1b576a572a5719596859285b2658265216575a4b594b194618485649854a6549654a254915481549361 box30300_10_gram79_run0_eq (box30300_10_gram79_run32_eq)

def box30300_10_gram79 : Tree 12 := .close 44 0x32103298319893b7b376b3855342973276a1936153613120321063a8b598539893b772b642b681963196b376a376a1b576a572a5719596859285b2658265216575a4b594b194618485649854a6549654a254915481549361
private theorem box30300_10_gram79_checked : box30300_10_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram79_run (by decide +kernel)

def box30300_10_gram77 : Tree 12 := .split 57 0x63a8319693b7b37697b576a5746575a4b361a36163a83196746575a4a36163a893b7b37697b576a5746575a4b361a36163a8746575a4a36163a8a1b5746575a4a6b1ba61a961a36175ba63a8a1b5746575a4a6b1ba61a361312096b8a1b57465216575a4618498548154ba617465b1658564 4 5 (108568458296878) box30300_10_gram78 box30300_10_gram79
private theorem box30300_10_gram77_checked : box30300_10_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box30300_10_gram77_run box30300_10_gram77_left_eq box30300_10_gram77_right_eq box30300_10_gram78_checked box30300_10_gram79_checked

private def box30300_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram76_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a721b671a67196b37676b576a5a1957195b285928575a4b594b194618498548154b3619361312097ba75ba63a8ba86a986b5865486a376b865b46574658265b16521659864b5648564a6549654))).map Grid.toRows)
private def box30300_10_gram80_run0 : Option (Grid 12) := box30300_10_gram80_run0Rows.map Grid.ofRows
private theorem box30300_10_gram80_run0_eq : (box30300_10_gram76_right.bind (run row30300Orientation.signs 32 0x32103298319893b731a721b671a67196b37676b576a5a1957195b285928575a4b594b194618498548154b3619361312097ba75ba63a8ba86a986b5865486a376b865b46574658265b16521659864b5648564a6549654)) = box30300_10_gram80_run0 := by decide +kernel

private def box30300_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_10_gram80_run0.bind (run row30300Orientation.signs 11 0x32103298319893b731a721b671a67196b37676b576a5))).map Grid.toRows)
private def box30300_10_gram80_run32 : Option (Grid 12) := box30300_10_gram80_run32Rows.map Grid.ofRows
private theorem box30300_10_gram80_run32_eq : (box30300_10_gram80_run0.bind (run row30300Orientation.signs 11 0x32103298319893b731a721b671a67196b37676b576a5)) = box30300_10_gram80_run32 := by decide +kernel

private theorem box30300_10_gram80_run : box30300_10_gram76_right.bind (run row30300Orientation.signs 43 0x32103298319893b731a721b671a67196b37676b576a5a1957195b285928575a4b594b194618498548154b3619361312097ba75ba63a8ba86a986b5865486a376b865b46574658265b16521659864b5648564a6549654) = box30300_10_gram80_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x32103298319893b731a721b671a67196b37676b576a5a1957195b285928575a4b594b194618498548154b3619361312097ba75ba63a8ba86a986b5865486a376b865b46574658265b16521659864b5648564a6549654 box30300_10_gram80_run0_eq (box30300_10_gram80_run32_eq)

def box30300_10_gram80 : Tree 12 := .close 43 0x32103298319893b731a721b671a67196b37676b576a5a1957195b285928575a4b594b194618498548154b3619361312097ba75ba63a8ba86a986b5865486a376b865b46574658265b16521659864b5648564a6549654
private theorem box30300_10_gram80_checked : box30300_10_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box30300_10_gram80_run (by decide +kernel)

def box30300_10_gram76 : Tree 12 := .split 19 0x93b8b594b1946184a6b18196b285b4658265b19421949864b5648564a6549654a25491548154 5 6 (96199646844170) box30300_10_gram77 box30300_10_gram80
private theorem box30300_10_gram76_checked : box30300_10_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram76_run box30300_10_gram76_left_eq box30300_10_gram76_right_eq box30300_10_gram77_checked box30300_10_gram80_checked

def box30300_10_gram64 : Tree 12 := .split 2 0xb465a654 4 5 (102957609001369) box30300_10_gram65 box30300_10_gram76
theorem box30300_10_gram64_checked : box30300_10_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box30300_10_gram64_run box30300_10_gram64_left_eq box30300_10_gram64_right_eq box30300_10_gram65_checked box30300_10_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
