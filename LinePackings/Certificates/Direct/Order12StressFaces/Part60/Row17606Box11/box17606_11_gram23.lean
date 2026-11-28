module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

/-! # Gram checks for row 17606 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram22_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_11_gram23_run0 : Option (Grid 12) := box17606_11_gram23_run0Rows.map Grid.ofRows
private theorem box17606_11_gram23_run0_eq : (box17606_11_gram22_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_11_gram23_run0 := by decide +kernel

private theorem box17606_11_gram23_run : box17606_11_gram22_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_11_gram23_run0 :=
  box17606_11_gram23_run0_eq

private def box17606_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram23_run0 0 0 1 5 (163571857746970) false).map Grid.toRows)
private def box17606_11_gram23_left : Option (Grid 12) := box17606_11_gram23_leftRows.map Grid.ofRows
private theorem box17606_11_gram23_left_eq : splitChild? row17606Orientation.signs box17606_11_gram23_run0 0 0 1 5 (163571857746970) false = box17606_11_gram23_left := by decide +kernel

private def box17606_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram23_run0 0 0 1 5 (163571857746970) true).map Grid.toRows)
private def box17606_11_gram23_right : Option (Grid 12) := box17606_11_gram23_rightRows.map Grid.ofRows
private theorem box17606_11_gram23_right_eq : splitChild? row17606Orientation.signs box17606_11_gram23_run0 0 0 1 5 (163571857746970) true = box17606_11_gram23_right := by decide +kernel

private def box17606_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051))).map Grid.toRows)
private def box17606_11_gram24_run0 : Option (Grid 12) := box17606_11_gram24_run0Rows.map Grid.ofRows
private theorem box17606_11_gram24_run0_eq : (box17606_11_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051)) = box17606_11_gram24_run0 := by decide +kernel

private theorem box17606_11_gram24_run : box17606_11_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051) = box17606_11_gram24_run0 :=
  box17606_11_gram24_run0_eq

private def box17606_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram24_run0 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box17606_11_gram24_left : Option (Grid 12) := box17606_11_gram24_leftRows.map Grid.ofRows
private theorem box17606_11_gram24_left_eq : splitChild? row17606Orientation.signs box17606_11_gram24_run0 0 0 0 5 (141247229609602) false = box17606_11_gram24_left := by decide +kernel

private def box17606_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram24_run0 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box17606_11_gram24_right : Option (Grid 12) := box17606_11_gram24_rightRows.map Grid.ofRows
private theorem box17606_11_gram24_right_eq : splitChild? row17606Orientation.signs box17606_11_gram24_run0 0 0 0 5 (141247229609602) true = box17606_11_gram24_right := by decide +kernel

private def box17606_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram24_left.bind (run row17606Orientation.signs 32 0xa095a052a287a295a853a087a3958095a875a853985385b195608592905282b1925021303210a395829570959265985385929560925098538592905282b192659560905292509265956090529265956095406052405121505310))).map Grid.toRows)
private def box17606_11_gram25_run0 : Option (Grid 12) := box17606_11_gram25_run0Rows.map Grid.ofRows
private theorem box17606_11_gram25_run0_eq : (box17606_11_gram24_left.bind (run row17606Orientation.signs 32 0xa095a052a287a295a853a087a3958095a875a853985385b195608592905282b1925021303210a395829570959265985385929560925098538592905282b192659560905292509265956090529265956095406052405121505310)) = box17606_11_gram25_run0 := by decide +kernel

private def box17606_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram25_run0.bind (run row17606Orientation.signs 13 0xa095a052a287a295a853a087a3958095a875a853985385b19560))).map Grid.toRows)
private def box17606_11_gram25_run32 : Option (Grid 12) := box17606_11_gram25_run32Rows.map Grid.ofRows
private theorem box17606_11_gram25_run32_eq : (box17606_11_gram25_run0.bind (run row17606Orientation.signs 13 0xa095a052a287a295a853a087a3958095a875a853985385b19560)) = box17606_11_gram25_run32 := by decide +kernel

private theorem box17606_11_gram25_run : box17606_11_gram24_left.bind (run row17606Orientation.signs 45 0xa095a052a287a295a853a087a3958095a875a853985385b195608592905282b1925021303210a395829570959265985385929560925098538592905282b192659560905292509265956090529265956095406052405121505310) = box17606_11_gram25_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0xa095a052a287a295a853a087a3958095a875a853985385b195608592905282b1925021303210a395829570959265985385929560925098538592905282b192659560905292509265956090529265956095406052405121505310 box17606_11_gram25_run0_eq (box17606_11_gram25_run32_eq)

private def box17606_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram25_run32 0 0 1 5 (141247229609602) false).map Grid.toRows)
private def box17606_11_gram25_left : Option (Grid 12) := box17606_11_gram25_leftRows.map Grid.ofRows
private theorem box17606_11_gram25_left_eq : splitChild? row17606Orientation.signs box17606_11_gram25_run32 0 0 1 5 (141247229609602) false = box17606_11_gram25_left := by decide +kernel

private def box17606_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram25_run32 0 0 1 5 (141247229609602) true).map Grid.toRows)
private def box17606_11_gram25_right : Option (Grid 12) := box17606_11_gram25_rightRows.map Grid.ofRows
private theorem box17606_11_gram25_right_eq : splitChild? row17606Orientation.signs box17606_11_gram25_run32 0 0 1 5 (141247229609602) true = box17606_11_gram25_right := by decide +kernel

private def box17606_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram25_left.bind (run row17606Orientation.signs 11 0xa052a287a895a064985385b182b14051a69021505310))).map Grid.toRows)
private def box17606_11_gram26_run0 : Option (Grid 12) := box17606_11_gram26_run0Rows.map Grid.ofRows
private theorem box17606_11_gram26_run0_eq : (box17606_11_gram25_left.bind (run row17606Orientation.signs 11 0xa052a287a895a064985385b182b14051a69021505310)) = box17606_11_gram26_run0 := by decide +kernel

private theorem box17606_11_gram26_run : box17606_11_gram25_left.bind (run row17606Orientation.signs 11 0xa052a287a895a064985385b182b14051a69021505310) = box17606_11_gram26_run0 :=
  box17606_11_gram26_run0_eq

def box17606_11_gram26 : Tree 12 := .close 11 0xa052a287a895a064985385b182b14051a69021505310
private theorem box17606_11_gram26_checked : box17606_11_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram26_run (by decide +kernel)

private def box17606_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram25_right.bind (run row17606Orientation.signs 16 0x105440a350a2a0524321a250a287a064a85385b182b142514051a69021505310))).map Grid.toRows)
private def box17606_11_gram27_run0 : Option (Grid 12) := box17606_11_gram27_run0Rows.map Grid.ofRows
private theorem box17606_11_gram27_run0_eq : (box17606_11_gram25_right.bind (run row17606Orientation.signs 16 0x105440a350a2a0524321a250a287a064a85385b182b142514051a69021505310)) = box17606_11_gram27_run0 := by decide +kernel

private theorem box17606_11_gram27_run : box17606_11_gram25_right.bind (run row17606Orientation.signs 16 0x105440a350a2a0524321a250a287a064a85385b182b142514051a69021505310) = box17606_11_gram27_run0 :=
  box17606_11_gram27_run0_eq

def box17606_11_gram27 : Tree 12 := .close 16 0x105440a350a2a0524321a250a287a064a85385b182b142514051a69021505310
private theorem box17606_11_gram27_checked : box17606_11_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram27_run (by decide +kernel)

def box17606_11_gram25 : Tree 12 := .split 45 0xa095a052a287a295a853a087a3958095a875a853985385b195608592905282b1925021303210a395829570959265985385929560925098538592905282b192659560905292509265956090529265956095406052405121505310 1 5 (141247229609602) box17606_11_gram26 box17606_11_gram27
private theorem box17606_11_gram25_checked : box17606_11_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram25_run box17606_11_gram25_left_eq box17606_11_gram25_right_eq box17606_11_gram26_checked box17606_11_gram27_checked

private def box17606_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram24_right.bind (run row17606Orientation.signs 3 0x605282b12150))).map Grid.toRows)
private def box17606_11_gram28_run0 : Option (Grid 12) := box17606_11_gram28_run0Rows.map Grid.ofRows
private theorem box17606_11_gram28_run0_eq : (box17606_11_gram24_right.bind (run row17606Orientation.signs 3 0x605282b12150)) = box17606_11_gram28_run0 := by decide +kernel

private theorem box17606_11_gram28_run : box17606_11_gram24_right.bind (run row17606Orientation.signs 3 0x605282b12150) = box17606_11_gram28_run0 :=
  box17606_11_gram28_run0_eq

private def box17606_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram28_run0 0 0 1 5 (141247229609602) false).map Grid.toRows)
private def box17606_11_gram28_left : Option (Grid 12) := box17606_11_gram28_leftRows.map Grid.ofRows
private theorem box17606_11_gram28_left_eq : splitChild? row17606Orientation.signs box17606_11_gram28_run0 0 0 1 5 (141247229609602) false = box17606_11_gram28_left := by decide +kernel

private def box17606_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram28_run0 0 0 1 5 (141247229609602) true).map Grid.toRows)
private def box17606_11_gram28_right : Option (Grid 12) := box17606_11_gram28_rightRows.map Grid.ofRows
private theorem box17606_11_gram28_right_eq : splitChild? row17606Orientation.signs box17606_11_gram28_run0 0 0 1 5 (141247229609602) true = box17606_11_gram28_right := by decide +kernel

private def box17606_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram28_left.bind (run row17606Orientation.signs 29 0xa690a64040a9a095a052a287a087a89580957095985397537032a041956094607385a875954385b182b132404310b15442514051852121505310))).map Grid.toRows)
private def box17606_11_gram29_run0 : Option (Grid 12) := box17606_11_gram29_run0Rows.map Grid.ofRows
private theorem box17606_11_gram29_run0_eq : (box17606_11_gram28_left.bind (run row17606Orientation.signs 29 0xa690a64040a9a095a052a287a087a89580957095985397537032a041956094607385a875954385b182b132404310b15442514051852121505310)) = box17606_11_gram29_run0 := by decide +kernel

private theorem box17606_11_gram29_run : box17606_11_gram28_left.bind (run row17606Orientation.signs 29 0xa690a64040a9a095a052a287a087a89580957095985397537032a041956094607385a875954385b182b132404310b15442514051852121505310) = box17606_11_gram29_run0 :=
  box17606_11_gram29_run0_eq

def box17606_11_gram29 : Tree 12 := .close 29 0xa690a64040a9a095a052a287a087a89580957095985397537032a041956094607385a875954385b182b132404310b15442514051852121505310
private theorem box17606_11_gram29_checked : box17606_11_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram29_run (by decide +kernel)

private def box17606_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram28_right.bind (run row17606Orientation.signs 32 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240a3857385a8758154a85342539052753285b14321324084b5a395738592658154425385b14321956095403240431084b5b15485b142514051a041852121505310))).map Grid.toRows)
private def box17606_11_gram30_run0 : Option (Grid 12) := box17606_11_gram30_run0Rows.map Grid.ofRows
private theorem box17606_11_gram30_run0_eq : (box17606_11_gram28_right.bind (run row17606Orientation.signs 32 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240a3857385a8758154a85342539052753285b14321324084b5a395738592658154425385b14321956095403240431084b5b15485b142514051a041852121505310)) = box17606_11_gram30_run0 := by decide +kernel

private def box17606_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram30_run0.bind (run row17606Orientation.signs 19 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240))).map Grid.toRows)
private def box17606_11_gram30_run32 : Option (Grid 12) := box17606_11_gram30_run32Rows.map Grid.ofRows
private theorem box17606_11_gram30_run32_eq : (box17606_11_gram30_run0.bind (run row17606Orientation.signs 19 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240)) = box17606_11_gram30_run32 := by decide +kernel

private theorem box17606_11_gram30_run : box17606_11_gram28_right.bind (run row17606Orientation.signs 51 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240a3857385a8758154a85342539052753285b14321324084b5a395738592658154425385b14321956095403240431084b5b15485b142514051a041852121505310) = box17606_11_gram30_run32 :=
  run_from_eq row17606Orientation.signs 32 19 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240a3857385a8758154a85342539052753285b14321324084b5a395738592658154425385b14321956095403240431084b5b15485b142514051a041852121505310 box17606_11_gram30_run0_eq (box17606_11_gram30_run32_eq)

def box17606_11_gram30 : Tree 12 := .close 51 0x90a440a3a052a287a895a395a095a385a8759853a543a243753285b182b14321956094603240a3857385a8758154a85342539052753285b14321324084b5a395738592658154425385b14321956095403240431084b5b15485b142514051a041852121505310
private theorem box17606_11_gram30_checked : box17606_11_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram30_run (by decide +kernel)

def box17606_11_gram28 : Tree 12 := .split 3 0x605282b12150 1 5 (141247229609602) box17606_11_gram29 box17606_11_gram30
private theorem box17606_11_gram28_checked : box17606_11_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram28_run box17606_11_gram28_left_eq box17606_11_gram28_right_eq box17606_11_gram29_checked box17606_11_gram30_checked

def box17606_11_gram24 : Tree 12 := .split 3 0x9460b1544051 0 5 (141247229609602) box17606_11_gram25 box17606_11_gram28
private theorem box17606_11_gram24_checked : box17606_11_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram24_run box17606_11_gram24_left_eq box17606_11_gram24_right_eq box17606_11_gram25_checked box17606_11_gram28_checked

private def box17606_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram23_right.bind (run row17606Orientation.signs 24 0x926521544253432195602130321021544253954343212130321021544253432194604250213043103210215440515310))).map Grid.toRows)
private def box17606_11_gram31_run0 : Option (Grid 12) := box17606_11_gram31_run0Rows.map Grid.ofRows
private theorem box17606_11_gram31_run0_eq : (box17606_11_gram23_right.bind (run row17606Orientation.signs 24 0x926521544253432195602130321021544253954343212130321021544253432194604250213043103210215440515310)) = box17606_11_gram31_run0 := by decide +kernel

private theorem box17606_11_gram31_run : box17606_11_gram23_right.bind (run row17606Orientation.signs 24 0x926521544253432195602130321021544253954343212130321021544253432194604250213043103210215440515310) = box17606_11_gram31_run0 :=
  box17606_11_gram31_run0_eq

private def box17606_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram31_run0 0 0 1 5 (185896485884338) false).map Grid.toRows)
private def box17606_11_gram31_left : Option (Grid 12) := box17606_11_gram31_leftRows.map Grid.ofRows
private theorem box17606_11_gram31_left_eq : splitChild? row17606Orientation.signs box17606_11_gram31_run0 0 0 1 5 (185896485884338) false = box17606_11_gram31_left := by decide +kernel

private def box17606_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram31_run0 0 0 1 5 (185896485884338) true).map Grid.toRows)
private def box17606_11_gram31_right : Option (Grid 12) := box17606_11_gram31_rightRows.map Grid.ofRows
private theorem box17606_11_gram31_right_eq : splitChild? row17606Orientation.signs box17606_11_gram31_run0 0 0 1 5 (185896485884338) true = box17606_11_gram31_right := by decide +kernel

private def box17606_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram31_left.bind (run row17606Orientation.signs 24 0x21303210215442b14321213032107385215485b1853282b142b12130321073a5b1542154425340514321213053103210))).map Grid.toRows)
private def box17606_11_gram32_run0 : Option (Grid 12) := box17606_11_gram32_run0Rows.map Grid.ofRows
private theorem box17606_11_gram32_run0_eq : (box17606_11_gram31_left.bind (run row17606Orientation.signs 24 0x21303210215442b14321213032107385215485b1853282b142b12130321073a5b1542154425340514321213053103210)) = box17606_11_gram32_run0 := by decide +kernel

private theorem box17606_11_gram32_run : box17606_11_gram31_left.bind (run row17606Orientation.signs 24 0x21303210215442b14321213032107385215485b1853282b142b12130321073a5b1542154425340514321213053103210) = box17606_11_gram32_run0 :=
  box17606_11_gram32_run0_eq

private def box17606_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram32_run0 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box17606_11_gram32_left : Option (Grid 12) := box17606_11_gram32_leftRows.map Grid.ofRows
private theorem box17606_11_gram32_left_eq : splitChild? row17606Orientation.signs box17606_11_gram32_run0 0 0 0 5 (141247229609602) false = box17606_11_gram32_left := by decide +kernel

private def box17606_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram32_run0 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box17606_11_gram32_right : Option (Grid 12) := box17606_11_gram32_rightRows.map Grid.ofRows
private theorem box17606_11_gram32_right_eq : splitChild? row17606Orientation.signs box17606_11_gram32_run0 0 0 0 5 (141247229609602) true = box17606_11_gram32_right := by decide +kernel

private def box17606_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram32_left.bind (run row17606Orientation.signs 19 0x3120328773a5a395a543753282b143219560213053203210a395738560527532956021505310))).map Grid.toRows)
private def box17606_11_gram33_run0 : Option (Grid 12) := box17606_11_gram33_run0Rows.map Grid.ofRows
private theorem box17606_11_gram33_run0_eq : (box17606_11_gram32_left.bind (run row17606Orientation.signs 19 0x3120328773a5a395a543753282b143219560213053203210a395738560527532956021505310)) = box17606_11_gram33_run0 := by decide +kernel

private theorem box17606_11_gram33_run : box17606_11_gram32_left.bind (run row17606Orientation.signs 19 0x3120328773a5a395a543753282b143219560213053203210a395738560527532956021505310) = box17606_11_gram33_run0 :=
  box17606_11_gram33_run0_eq

def box17606_11_gram33 : Tree 12 := .close 19 0x3120328773a5a395a543753282b143219560213053203210a395738560527532956021505310
private theorem box17606_11_gram33_checked : box17606_11_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram33_run (by decide +kernel)

private def box17606_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram32_right.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a243905263424321956032402130a395926542539052432195603240213092652154425390524321956032402130926542539052956032409265425390526052405295605310))).map Grid.toRows)
private def box17606_11_gram34_run0 : Option (Grid 12) := box17606_11_gram34_run0Rows.map Grid.ofRows
private theorem box17606_11_gram34_run0_eq : (box17606_11_gram32_right.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a243905263424321956032402130a395926542539052432195603240213092652154425390524321956032402130926542539052956032409265425390526052405295605310)) = box17606_11_gram34_run0 := by decide +kernel

private def box17606_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram34_run0.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a24390526342))).map Grid.toRows)
private def box17606_11_gram34_run32 : Option (Grid 12) := box17606_11_gram34_run32Rows.map Grid.ofRows
private theorem box17606_11_gram34_run32_eq : (box17606_11_gram34_run0.bind (run row17606Orientation.signs 32 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a24390526342)) = box17606_11_gram34_run32 := by decide +kernel

private def box17606_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram34_run32.bind (run row17606Orientation.signs 5 0x328773a5a395a543a342))).map Grid.toRows)
private def box17606_11_gram34_run64 : Option (Grid 12) := box17606_11_gram34_run64Rows.map Grid.ofRows
private theorem box17606_11_gram34_run64_eq : (box17606_11_gram34_run32.bind (run row17606Orientation.signs 5 0x328773a5a395a543a342)) = box17606_11_gram34_run64 := by decide +kernel

private theorem box17606_11_gram34_run : box17606_11_gram32_right.bind (run row17606Orientation.signs 69 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a243905263424321956032402130a395926542539052432195603240213092652154425390524321956032402130926542539052956032409265425390526052405295605310) = box17606_11_gram34_run64 :=
  run_from_eq row17606Orientation.signs 32 37 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a243905263424321956032402130a395926542539052432195603240213092652154425390524321956032402130926542539052956032409265425390526052405295605310 box17606_11_gram34_run0_eq (run_from_eq row17606Orientation.signs 32 5 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a24390526342 box17606_11_gram34_run32_eq (box17606_11_gram34_run64_eq))

def box17606_11_gram34 : Tree 12 := .close 69 0x328773a5a395a543a342753282b143219560324021b882a7a2875396a395a8534253a543a2437382905282b1639095603240213082a773a5a39592652154a8534253a543a243905263424321956032402130a395926542539052432195603240213092652154425390524321956032402130926542539052956032409265425390526052405295605310
private theorem box17606_11_gram34_checked : box17606_11_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram34_run (by decide +kernel)

def box17606_11_gram32 : Tree 12 := .split 24 0x21303210215442b14321213032107385215485b1853282b142b12130321073a5b1542154425340514321213053103210 0 5 (141247229609602) box17606_11_gram33 box17606_11_gram34
private theorem box17606_11_gram32_checked : box17606_11_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram32_run box17606_11_gram32_left_eq box17606_11_gram32_right_eq box17606_11_gram33_checked box17606_11_gram34_checked

private def box17606_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram31_right.bind (run row17606Orientation.signs 17 0x325121303210539651b421b46342b14242b143212130321021b4b154425353103210))).map Grid.toRows)
private def box17606_11_gram35_run0 : Option (Grid 12) := box17606_11_gram35_run0Rows.map Grid.ofRows
private theorem box17606_11_gram35_run0_eq : (box17606_11_gram31_right.bind (run row17606Orientation.signs 17 0x325121303210539651b421b46342b14242b143212130321021b4b154425353103210)) = box17606_11_gram35_run0 := by decide +kernel

private theorem box17606_11_gram35_run : box17606_11_gram31_right.bind (run row17606Orientation.signs 17 0x325121303210539651b421b46342b14242b143212130321021b4b154425353103210) = box17606_11_gram35_run0 :=
  box17606_11_gram35_run0_eq

def box17606_11_gram35 : Tree 12 := .close 17 0x325121303210539651b421b46342b14242b143212130321021b4b154425353103210
private theorem box17606_11_gram35_checked : box17606_11_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram35_run (by decide +kernel)

def box17606_11_gram31 : Tree 12 := .split 24 0x926521544253432195602130321021544253954343212130321021544253432194604250213043103210215440515310 1 5 (185896485884338) box17606_11_gram32 box17606_11_gram35
private theorem box17606_11_gram31_checked : box17606_11_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram31_run box17606_11_gram31_left_eq box17606_11_gram31_right_eq box17606_11_gram32_checked box17606_11_gram35_checked

def box17606_11_gram23 : Tree 12 := .split 1 0x6052 1 5 (163571857746970) box17606_11_gram24 box17606_11_gram31
theorem box17606_11_gram23_checked : box17606_11_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram23_run box17606_11_gram23_left_eq box17606_11_gram23_right_eq box17606_11_gram24_checked box17606_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
