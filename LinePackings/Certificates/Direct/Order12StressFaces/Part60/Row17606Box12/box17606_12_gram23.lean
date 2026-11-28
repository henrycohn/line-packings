module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box12.Bounds

/-! # Gram checks for row 17606 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram22_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_12_gram23_run0 : Option (Grid 12) := box17606_12_gram23_run0Rows.map Grid.ofRows
private theorem box17606_12_gram23_run0_eq : (box17606_12_gram22_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_12_gram23_run0 := by decide +kernel

private theorem box17606_12_gram23_run : box17606_12_gram22_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_12_gram23_run0 :=
  box17606_12_gram23_run0_eq

private def box17606_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram23_run0 0 0 1 5 (164106066822922) false).map Grid.toRows)
private def box17606_12_gram23_left : Option (Grid 12) := box17606_12_gram23_leftRows.map Grid.ofRows
private theorem box17606_12_gram23_left_eq : splitChild? row17606Orientation.signs box17606_12_gram23_run0 0 0 1 5 (164106066822922) false = box17606_12_gram23_left := by decide +kernel

private def box17606_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram23_run0 0 0 1 5 (164106066822922) true).map Grid.toRows)
private def box17606_12_gram23_right : Option (Grid 12) := box17606_12_gram23_rightRows.map Grid.ofRows
private theorem box17606_12_gram23_right_eq : splitChild? row17606Orientation.signs box17606_12_gram23_run0 0 0 1 5 (164106066822922) true = box17606_12_gram23_right := by decide +kernel

private def box17606_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram23_left.bind (run row17606Orientation.signs 1 0xb154))).map Grid.toRows)
private def box17606_12_gram24_run0 : Option (Grid 12) := box17606_12_gram24_run0Rows.map Grid.ofRows
private theorem box17606_12_gram24_run0_eq : (box17606_12_gram23_left.bind (run row17606Orientation.signs 1 0xb154)) = box17606_12_gram24_run0 := by decide +kernel

private theorem box17606_12_gram24_run : box17606_12_gram23_left.bind (run row17606Orientation.signs 1 0xb154) = box17606_12_gram24_run0 :=
  box17606_12_gram24_run0_eq

private def box17606_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram24_run0 0 0 0 5 (141863825270063) false).map Grid.toRows)
private def box17606_12_gram24_left : Option (Grid 12) := box17606_12_gram24_leftRows.map Grid.ofRows
private theorem box17606_12_gram24_left_eq : splitChild? row17606Orientation.signs box17606_12_gram24_run0 0 0 0 5 (141863825270063) false = box17606_12_gram24_left := by decide +kernel

private def box17606_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram24_run0 0 0 0 5 (141863825270063) true).map Grid.toRows)
private def box17606_12_gram24_right : Option (Grid 12) := box17606_12_gram24_rightRows.map Grid.ofRows
private theorem box17606_12_gram24_right_eq : splitChild? row17606Orientation.signs box17606_12_gram24_run0 0 0 0 5 (141863825270063) true = box17606_12_gram24_right := by decide +kernel

private def box17606_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram24_left.bind (run row17606Orientation.signs 25 0x905292659560905292659560213032109052926595609052213032109265956021303210956282b1a0419260605240512150))).map Grid.toRows)
private def box17606_12_gram25_run0 : Option (Grid 12) := box17606_12_gram25_run0Rows.map Grid.ofRows
private theorem box17606_12_gram25_run0_eq : (box17606_12_gram24_left.bind (run row17606Orientation.signs 25 0x905292659560905292659560213032109052926595609052213032109265956021303210956282b1a0419260605240512150)) = box17606_12_gram25_run0 := by decide +kernel

private theorem box17606_12_gram25_run : box17606_12_gram24_left.bind (run row17606Orientation.signs 25 0x905292659560905292659560213032109052926595609052213032109265956021303210956282b1a0419260605240512150) = box17606_12_gram25_run0 :=
  box17606_12_gram25_run0_eq

private def box17606_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram25_run0 0 0 1 5 (141863825270063) false).map Grid.toRows)
private def box17606_12_gram25_left : Option (Grid 12) := box17606_12_gram25_leftRows.map Grid.ofRows
private theorem box17606_12_gram25_left_eq : splitChild? row17606Orientation.signs box17606_12_gram25_run0 0 0 1 5 (141863825270063) false = box17606_12_gram25_left := by decide +kernel

private def box17606_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram25_run0 0 0 1 5 (141863825270063) true).map Grid.toRows)
private def box17606_12_gram25_right : Option (Grid 12) := box17606_12_gram25_rightRows.map Grid.ofRows
private theorem box17606_12_gram25_right_eq : splitChild? row17606Orientation.signs box17606_12_gram25_run0 0 0 1 5 (141863825270063) true = box17606_12_gram25_right := by decide +kernel

private def box17606_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram25_left.bind (run row17606Orientation.signs 32 0xa543a562a652a34242514321a690a287a895215442a3a243a05285b182b143213210a287a087a895a395a09580957095a875b154985385b182b14251852121505310))).map Grid.toRows)
private def box17606_12_gram26_run0 : Option (Grid 12) := box17606_12_gram26_run0Rows.map Grid.ofRows
private theorem box17606_12_gram26_run0_eq : (box17606_12_gram25_left.bind (run row17606Orientation.signs 32 0xa543a562a652a34242514321a690a287a895215442a3a243a05285b182b143213210a287a087a895a395a09580957095a875b154985385b182b14251852121505310)) = box17606_12_gram26_run0 := by decide +kernel

private def box17606_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram26_run0.bind (run row17606Orientation.signs 1 0xa543))).map Grid.toRows)
private def box17606_12_gram26_run32 : Option (Grid 12) := box17606_12_gram26_run32Rows.map Grid.ofRows
private theorem box17606_12_gram26_run32_eq : (box17606_12_gram26_run0.bind (run row17606Orientation.signs 1 0xa543)) = box17606_12_gram26_run32 := by decide +kernel

private theorem box17606_12_gram26_run : box17606_12_gram25_left.bind (run row17606Orientation.signs 33 0xa543a562a652a34242514321a690a287a895215442a3a243a05285b182b143213210a287a087a895a395a09580957095a875b154985385b182b14251852121505310) = box17606_12_gram26_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0xa543a562a652a34242514321a690a287a895215442a3a243a05285b182b143213210a287a087a895a395a09580957095a875b154985385b182b14251852121505310 box17606_12_gram26_run0_eq (box17606_12_gram26_run32_eq)

def box17606_12_gram26 : Tree 12 := .close 33 0xa543a562a652a34242514321a690a287a895215442a3a243a05285b182b143213210a287a087a895a395a09580957095a875b154985385b182b14251852121505310
private theorem box17606_12_gram26_checked : box17606_12_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram26_run (by decide +kernel)

private def box17606_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram25_right.bind (run row17606Orientation.signs 29 0x105440a350a2a052a3424251432121303210a287a395a095a853a543a24385b182b14251432121303210a395b154853242514051956021505310))).map Grid.toRows)
private def box17606_12_gram27_run0 : Option (Grid 12) := box17606_12_gram27_run0Rows.map Grid.ofRows
private theorem box17606_12_gram27_run0_eq : (box17606_12_gram25_right.bind (run row17606Orientation.signs 29 0x105440a350a2a052a3424251432121303210a287a395a095a853a543a24385b182b14251432121303210a395b154853242514051956021505310)) = box17606_12_gram27_run0 := by decide +kernel

private theorem box17606_12_gram27_run : box17606_12_gram25_right.bind (run row17606Orientation.signs 29 0x105440a350a2a052a3424251432121303210a287a395a095a853a543a24385b182b14251432121303210a395b154853242514051956021505310) = box17606_12_gram27_run0 :=
  box17606_12_gram27_run0_eq

def box17606_12_gram27 : Tree 12 := .close 29 0x105440a350a2a052a3424251432121303210a287a395a095a853a543a24385b182b14251432121303210a395b154853242514051956021505310
private theorem box17606_12_gram27_checked : box17606_12_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram27_run (by decide +kernel)

def box17606_12_gram25 : Tree 12 := .split 25 0x905292659560905292659560213032109052926595609052213032109265956021303210956282b1a0419260605240512150 1 5 (141863825270063) box17606_12_gram26 box17606_12_gram27
private theorem box17606_12_gram25_checked : box17606_12_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram25_run box17606_12_gram25_left_eq box17606_12_gram25_right_eq box17606_12_gram26_checked box17606_12_gram27_checked

private def box17606_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150))).map Grid.toRows)
private def box17606_12_gram28_run0 : Option (Grid 12) := box17606_12_gram28_run0Rows.map Grid.ofRows
private theorem box17606_12_gram28_run0_eq : (box17606_12_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150)) = box17606_12_gram28_run0 := by decide +kernel

private theorem box17606_12_gram28_run : box17606_12_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150) = box17606_12_gram28_run0 :=
  box17606_12_gram28_run0_eq

private def box17606_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram28_run0 0 0 1 5 (141863825270063) false).map Grid.toRows)
private def box17606_12_gram28_left : Option (Grid 12) := box17606_12_gram28_leftRows.map Grid.ofRows
private theorem box17606_12_gram28_left_eq : splitChild? row17606Orientation.signs box17606_12_gram28_run0 0 0 1 5 (141863825270063) false = box17606_12_gram28_left := by decide +kernel

private def box17606_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram28_run0 0 0 1 5 (141863825270063) true).map Grid.toRows)
private def box17606_12_gram28_right : Option (Grid 12) := box17606_12_gram28_rightRows.map Grid.ofRows
private theorem box17606_12_gram28_right_eq : splitChild? row17606Orientation.signs box17606_12_gram28_run0 0 0 1 5 (141863825270063) true = box17606_12_gram28_right := by decide +kernel

private def box17606_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram28_left.bind (run row17606Orientation.signs 32 0x64a0a69040a9a095a0524031432195609460a287a853a243905285b182b1a395926581549560324084b5a053954385b14310b15442514051a041852121505310))).map Grid.toRows)
private def box17606_12_gram29_run0 : Option (Grid 12) := box17606_12_gram29_run0Rows.map Grid.ofRows
private theorem box17606_12_gram29_run0_eq : (box17606_12_gram28_left.bind (run row17606Orientation.signs 32 0x64a0a69040a9a095a0524031432195609460a287a853a243905285b182b1a395926581549560324084b5a053954385b14310b15442514051a041852121505310)) = box17606_12_gram29_run0 := by decide +kernel

private theorem box17606_12_gram29_run : box17606_12_gram28_left.bind (run row17606Orientation.signs 32 0x64a0a69040a9a095a0524031432195609460a287a853a243905285b182b1a395926581549560324084b5a053954385b14310b15442514051a041852121505310) = box17606_12_gram29_run0 :=
  box17606_12_gram29_run0_eq

def box17606_12_gram29 : Tree 12 := .close 32 0x64a0a69040a9a095a0524031432195609460a287a853a243905285b182b1a395926581549560324084b5a053954385b14310b15442514051a041852121505310
private theorem box17606_12_gram29_checked : box17606_12_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram29_run (by decide +kernel)

private def box17606_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram28_right.bind (run row17606Orientation.signs 32 0xa690a64040a9a095a543a05295609460a287a395a853a543a243905285b182b14321a39592658154425343219560324084b54253a053905285b13240926581544321956095403240431084b5b15485b142514051852121505310))).map Grid.toRows)
private def box17606_12_gram30_run0 : Option (Grid 12) := box17606_12_gram30_run0Rows.map Grid.ofRows
private theorem box17606_12_gram30_run0_eq : (box17606_12_gram28_right.bind (run row17606Orientation.signs 32 0xa690a64040a9a095a543a05295609460a287a395a853a543a243905285b182b14321a39592658154425343219560324084b54253a053905285b13240926581544321956095403240431084b5b15485b142514051852121505310)) = box17606_12_gram30_run0 := by decide +kernel

private def box17606_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram30_run0.bind (run row17606Orientation.signs 13 0xa690a64040a9a095a543a05295609460a287a395a853a543a243))).map Grid.toRows)
private def box17606_12_gram30_run32 : Option (Grid 12) := box17606_12_gram30_run32Rows.map Grid.ofRows
private theorem box17606_12_gram30_run32_eq : (box17606_12_gram30_run0.bind (run row17606Orientation.signs 13 0xa690a64040a9a095a543a05295609460a287a395a853a543a243)) = box17606_12_gram30_run32 := by decide +kernel

private theorem box17606_12_gram30_run : box17606_12_gram28_right.bind (run row17606Orientation.signs 45 0xa690a64040a9a095a543a05295609460a287a395a853a543a243905285b182b14321a39592658154425343219560324084b54253a053905285b13240926581544321956095403240431084b5b15485b142514051852121505310) = box17606_12_gram30_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0xa690a64040a9a095a543a05295609460a287a395a853a543a243905285b182b14321a39592658154425343219560324084b54253a053905285b13240926581544321956095403240431084b5b15485b142514051852121505310 box17606_12_gram30_run0_eq (box17606_12_gram30_run32_eq)

def box17606_12_gram30 : Tree 12 := .close 45 0xa690a64040a9a095a543a05295609460a287a395a853a543a243905285b182b14321a39592658154425343219560324084b54253a053905285b13240926581544321956095403240431084b5b15485b142514051852121505310
private theorem box17606_12_gram30_checked : box17606_12_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram30_run (by decide +kernel)

def box17606_12_gram28 : Tree 12 := .split 5 0x9460605282b140512150 1 5 (141863825270063) box17606_12_gram29 box17606_12_gram30
private theorem box17606_12_gram28_checked : box17606_12_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram28_run box17606_12_gram28_left_eq box17606_12_gram28_right_eq box17606_12_gram29_checked box17606_12_gram30_checked

def box17606_12_gram24 : Tree 12 := .split 1 0xb154 0 5 (141863825270063) box17606_12_gram25 box17606_12_gram28
private theorem box17606_12_gram24_checked : box17606_12_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram24_run box17606_12_gram24_left_eq box17606_12_gram24_right_eq box17606_12_gram25_checked box17606_12_gram28_checked

private def box17606_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram23_right.bind (run row17606Orientation.signs 20 0x21544253432121303210425395439143432121303210215494604250213043103210405121505310))).map Grid.toRows)
private def box17606_12_gram31_run0 : Option (Grid 12) := box17606_12_gram31_run0Rows.map Grid.ofRows
private theorem box17606_12_gram31_run0_eq : (box17606_12_gram23_right.bind (run row17606Orientation.signs 20 0x21544253432121303210425395439143432121303210215494604250213043103210405121505310)) = box17606_12_gram31_run0 := by decide +kernel

private theorem box17606_12_gram31_run : box17606_12_gram23_right.bind (run row17606Orientation.signs 20 0x21544253432121303210425395439143432121303210215494604250213043103210405121505310) = box17606_12_gram31_run0 :=
  box17606_12_gram31_run0_eq

private def box17606_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram31_run0 0 0 0 5 (141863825270063) false).map Grid.toRows)
private def box17606_12_gram31_left : Option (Grid 12) := box17606_12_gram31_leftRows.map Grid.ofRows
private theorem box17606_12_gram31_left_eq : splitChild? row17606Orientation.signs box17606_12_gram31_run0 0 0 0 5 (141863825270063) false = box17606_12_gram31_left := by decide +kernel

private def box17606_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram31_run0 0 0 0 5 (141863825270063) true).map Grid.toRows)
private def box17606_12_gram31_right : Option (Grid 12) := box17606_12_gram31_rightRows.map Grid.ofRows
private theorem box17606_12_gram31_right_eq : splitChild? row17606Orientation.signs box17606_12_gram31_run0 0 0 0 5 (141863825270063) true = box17606_12_gram31_right := by decide +kernel

private def box17606_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram31_left.bind (run row17606Orientation.signs 32 0x521021b882a7b154a853a543a24385b143212130532051203210a395b1544253a543853282b14321956021305320512053103210a395b1544253605295602150213053203210))).map Grid.toRows)
private def box17606_12_gram32_run0 : Option (Grid 12) := box17606_12_gram32_run0Rows.map Grid.ofRows
private theorem box17606_12_gram32_run0_eq : (box17606_12_gram31_left.bind (run row17606Orientation.signs 32 0x521021b882a7b154a853a543a24385b143212130532051203210a395b1544253a543853282b14321956021305320512053103210a395b1544253605295602150213053203210)) = box17606_12_gram32_run0 := by decide +kernel

private def box17606_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram32_run0.bind (run row17606Orientation.signs 3 0x521021b882a7))).map Grid.toRows)
private def box17606_12_gram32_run32 : Option (Grid 12) := box17606_12_gram32_run32Rows.map Grid.ofRows
private theorem box17606_12_gram32_run32_eq : (box17606_12_gram32_run0.bind (run row17606Orientation.signs 3 0x521021b882a7)) = box17606_12_gram32_run32 := by decide +kernel

private theorem box17606_12_gram32_run : box17606_12_gram31_left.bind (run row17606Orientation.signs 35 0x521021b882a7b154a853a543a24385b143212130532051203210a395b1544253a543853282b14321956021305320512053103210a395b1544253605295602150213053203210) = box17606_12_gram32_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x521021b882a7b154a853a543a24385b143212130532051203210a395b1544253a543853282b14321956021305320512053103210a395b1544253605295602150213053203210 box17606_12_gram32_run0_eq (box17606_12_gram32_run32_eq)

def box17606_12_gram32 : Tree 12 := .close 35 0x521021b882a7b154a853a543a24385b143212130532051203210a395b1544253a543853282b14321956021305320512053103210a395b1544253605295602150213053203210
private theorem box17606_12_gram32_checked : box17606_12_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram32_run (by decide +kernel)

private def box17606_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram31_right.bind (run row17606Orientation.signs 32 0xa395a5439052853282b1a3959265b1542154519395609130213032105396639021544253905292654321956021544253905221303210926595602130321090522130926595609052926595606352605253103210))).map Grid.toRows)
private def box17606_12_gram33_run0 : Option (Grid 12) := box17606_12_gram33_run0Rows.map Grid.ofRows
private theorem box17606_12_gram33_run0_eq : (box17606_12_gram31_right.bind (run row17606Orientation.signs 32 0xa395a5439052853282b1a3959265b1542154519395609130213032105396639021544253905292654321956021544253905221303210926595602130321090522130926595609052926595606352605253103210)) = box17606_12_gram33_run0 := by decide +kernel

private def box17606_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram33_run0.bind (run row17606Orientation.signs 10 0xa395a5439052853282b1a3959265b15421545193))).map Grid.toRows)
private def box17606_12_gram33_run32 : Option (Grid 12) := box17606_12_gram33_run32Rows.map Grid.ofRows
private theorem box17606_12_gram33_run32_eq : (box17606_12_gram33_run0.bind (run row17606Orientation.signs 10 0xa395a5439052853282b1a3959265b15421545193)) = box17606_12_gram33_run32 := by decide +kernel

private theorem box17606_12_gram33_run : box17606_12_gram31_right.bind (run row17606Orientation.signs 42 0xa395a5439052853282b1a3959265b1542154519395609130213032105396639021544253905292654321956021544253905221303210926595602130321090522130926595609052926595606352605253103210) = box17606_12_gram33_run32 :=
  run_from_eq row17606Orientation.signs 32 10 0xa395a5439052853282b1a3959265b1542154519395609130213032105396639021544253905292654321956021544253905221303210926595602130321090522130926595609052926595606352605253103210 box17606_12_gram33_run0_eq (box17606_12_gram33_run32_eq)

private def box17606_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram33_run32 0 0 1 5 (181493775913058) false).map Grid.toRows)
private def box17606_12_gram33_left : Option (Grid 12) := box17606_12_gram33_leftRows.map Grid.ofRows
private theorem box17606_12_gram33_left_eq : splitChild? row17606Orientation.signs box17606_12_gram33_run32 0 0 1 5 (181493775913058) false = box17606_12_gram33_left := by decide +kernel

private def box17606_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_12_gram33_run32 0 0 1 5 (181493775913058) true).map Grid.toRows)
private def box17606_12_gram33_right : Option (Grid 12) := box17606_12_gram33_rightRows.map Grid.ofRows
private theorem box17606_12_gram33_right_eq : splitChild? row17606Orientation.signs box17606_12_gram33_run32 0 0 1 5 (181493775913058) true = box17606_12_gram33_right := by decide +kernel

private def box17606_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram33_left.bind (run row17606Orientation.signs 7 0x21b882a7b154a853a253a54385b1))).map Grid.toRows)
private def box17606_12_gram34_run0 : Option (Grid 12) := box17606_12_gram34_run0Rows.map Grid.ofRows
private theorem box17606_12_gram34_run0_eq : (box17606_12_gram33_left.bind (run row17606Orientation.signs 7 0x21b882a7b154a853a253a54385b1)) = box17606_12_gram34_run0 := by decide +kernel

private theorem box17606_12_gram34_run : box17606_12_gram33_left.bind (run row17606Orientation.signs 7 0x21b882a7b154a853a253a54385b1) = box17606_12_gram34_run0 :=
  box17606_12_gram34_run0_eq

def box17606_12_gram34 : Tree 12 := .close 7 0x21b882a7b154a853a253a54385b1
private theorem box17606_12_gram34_checked : box17606_12_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box17606_12_gram34_run (by decide +kernel)

private def box17606_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_12_gram33_right.bind (run row17606Orientation.signs 16 0x21b882a721b4b1545193a853a2534253a543853282b143212150913053103210))).map Grid.toRows)
private def box17606_12_gram35_run0 : Option (Grid 12) := box17606_12_gram35_run0Rows.map Grid.ofRows
private theorem box17606_12_gram35_run0_eq : (box17606_12_gram33_right.bind (run row17606Orientation.signs 16 0x21b882a721b4b1545193a853a2534253a543853282b143212150913053103210)) = box17606_12_gram35_run0 := by decide +kernel

private theorem box17606_12_gram35_run : box17606_12_gram33_right.bind (run row17606Orientation.signs 16 0x21b882a721b4b1545193a853a2534253a543853282b143212150913053103210) = box17606_12_gram35_run0 :=
  box17606_12_gram35_run0_eq

def box17606_12_gram35 : Tree 12 := .close 16 0x21b882a721b4b1545193a853a2534253a543853282b143212150913053103210
private theorem box17606_12_gram35_checked : box17606_12_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box17606_12_gram35_run (by decide +kernel)

def box17606_12_gram33 : Tree 12 := .split 42 0xa395a5439052853282b1a3959265b1542154519395609130213032105396639021544253905292654321956021544253905221303210926595602130321090522130926595609052926595606352605253103210 1 5 (181493775913058) box17606_12_gram34 box17606_12_gram35
private theorem box17606_12_gram33_checked : box17606_12_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram33_run box17606_12_gram33_left_eq box17606_12_gram33_right_eq box17606_12_gram34_checked box17606_12_gram35_checked

def box17606_12_gram31 : Tree 12 := .split 20 0x21544253432121303210425395439143432121303210215494604250213043103210405121505310 0 5 (141863825270063) box17606_12_gram32 box17606_12_gram33
private theorem box17606_12_gram31_checked : box17606_12_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box17606_12_gram31_run box17606_12_gram31_left_eq box17606_12_gram31_right_eq box17606_12_gram32_checked box17606_12_gram33_checked

def box17606_12_gram23 : Tree 12 := .split 1 0x6052 1 5 (164106066822922) box17606_12_gram24 box17606_12_gram31
theorem box17606_12_gram23_checked : box17606_12_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_12_gram23_run box17606_12_gram23_left_eq box17606_12_gram23_right_eq box17606_12_gram24_checked box17606_12_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
