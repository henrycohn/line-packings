module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds

/-! # Gram checks for row 17606 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram16_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_9_gram17_run0 : Option (Grid 12) := box17606_9_gram17_run0Rows.map Grid.ofRows
private theorem box17606_9_gram17_run0_eq : (box17606_9_gram16_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_9_gram17_run0 := by decide +kernel

private theorem box17606_9_gram17_run : box17606_9_gram16_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_9_gram17_run0 :=
  box17606_9_gram17_run0_eq

private def box17606_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram17_run0 0 0 1 5 (162505405643904) false).map Grid.toRows)
private def box17606_9_gram17_left : Option (Grid 12) := box17606_9_gram17_leftRows.map Grid.ofRows
private theorem box17606_9_gram17_left_eq : splitChild? row17606Orientation.signs box17606_9_gram17_run0 0 0 1 5 (162505405643904) false = box17606_9_gram17_left := by decide +kernel

private def box17606_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram17_run0 0 0 1 5 (162505405643904) true).map Grid.toRows)
private def box17606_9_gram17_right : Option (Grid 12) := box17606_9_gram17_rightRows.map Grid.ofRows
private theorem box17606_9_gram17_right_eq : splitChild? row17606Orientation.signs box17606_9_gram17_run0 0 0 1 5 (162505405643904) true = box17606_9_gram17_right := by decide +kernel

private def box17606_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051))).map Grid.toRows)
private def box17606_9_gram18_run0 : Option (Grid 12) := box17606_9_gram18_run0Rows.map Grid.ofRows
private theorem box17606_9_gram18_run0_eq : (box17606_9_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051)) = box17606_9_gram18_run0 := by decide +kernel

private theorem box17606_9_gram18_run : box17606_9_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051) = box17606_9_gram18_run0 :=
  box17606_9_gram18_run0_eq

private def box17606_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram18_run0 0 0 0 5 (140016987361936) false).map Grid.toRows)
private def box17606_9_gram18_left : Option (Grid 12) := box17606_9_gram18_leftRows.map Grid.ofRows
private theorem box17606_9_gram18_left_eq : splitChild? row17606Orientation.signs box17606_9_gram18_run0 0 0 0 5 (140016987361936) false = box17606_9_gram18_left := by decide +kernel

private def box17606_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram18_run0 0 0 0 5 (140016987361936) true).map Grid.toRows)
private def box17606_9_gram18_right : Option (Grid 12) := box17606_9_gram18_rightRows.map Grid.ofRows
private theorem box17606_9_gram18_right_eq : splitChild? row17606Orientation.signs box17606_9_gram18_run0 0 0 0 5 (140016987361936) true = box17606_9_gram18_right := by decide +kernel

private def box17606_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram18_left.bind (run row17606Orientation.signs 28 0xa05450a2a562a052a690a287a087a895a295a0958095a875985385b1859282b195609052925070959265a041956095406052405121505310))).map Grid.toRows)
private def box17606_9_gram19_run0 : Option (Grid 12) := box17606_9_gram19_run0Rows.map Grid.ofRows
private theorem box17606_9_gram19_run0_eq : (box17606_9_gram18_left.bind (run row17606Orientation.signs 28 0xa05450a2a562a052a690a287a087a895a295a0958095a875985385b1859282b195609052925070959265a041956095406052405121505310)) = box17606_9_gram19_run0 := by decide +kernel

private theorem box17606_9_gram19_run : box17606_9_gram18_left.bind (run row17606Orientation.signs 28 0xa05450a2a562a052a690a287a087a895a295a0958095a875985385b1859282b195609052925070959265a041956095406052405121505310) = box17606_9_gram19_run0 :=
  box17606_9_gram19_run0_eq

def box17606_9_gram19 : Tree 12 := .close 28 0xa05450a2a562a052a690a287a087a895a295a0958095a875985385b1859282b195609052925070959265a041956095406052405121505310
private theorem box17606_9_gram19_checked : box17606_9_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram19_run (by decide +kernel)

private def box17606_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram18_right.bind (run row17606Orientation.signs 32 0xa540a52040a9a287a095a85350a2a0524061a287a895a395a295a095619398536390956094609250631061939052639591859265985395606310956285b1a0418521926061506152605282b121505310))).map Grid.toRows)
private def box17606_9_gram20_run0 : Option (Grid 12) := box17606_9_gram20_run0Rows.map Grid.ofRows
private theorem box17606_9_gram20_run0_eq : (box17606_9_gram18_right.bind (run row17606Orientation.signs 32 0xa540a52040a9a287a095a85350a2a0524061a287a895a395a295a095619398536390956094609250631061939052639591859265985395606310956285b1a0418521926061506152605282b121505310)) = box17606_9_gram20_run0 := by decide +kernel

private def box17606_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram20_run0.bind (run row17606Orientation.signs 8 0xa540a52040a9a287a095a85350a2a052))).map Grid.toRows)
private def box17606_9_gram20_run32 : Option (Grid 12) := box17606_9_gram20_run32Rows.map Grid.ofRows
private theorem box17606_9_gram20_run32_eq : (box17606_9_gram20_run0.bind (run row17606Orientation.signs 8 0xa540a52040a9a287a095a85350a2a052)) = box17606_9_gram20_run32 := by decide +kernel

private theorem box17606_9_gram20_run : box17606_9_gram18_right.bind (run row17606Orientation.signs 40 0xa540a52040a9a287a095a85350a2a0524061a287a895a395a295a095619398536390956094609250631061939052639591859265985395606310956285b1a0418521926061506152605282b121505310) = box17606_9_gram20_run32 :=
  run_from_eq row17606Orientation.signs 32 8 0xa540a52040a9a287a095a85350a2a0524061a287a895a395a295a095619398536390956094609250631061939052639591859265985395606310956285b1a0418521926061506152605282b121505310 box17606_9_gram20_run0_eq (box17606_9_gram20_run32_eq)

def box17606_9_gram20 : Tree 12 := .close 40 0xa540a52040a9a287a095a85350a2a0524061a287a895a395a295a095619398536390956094609250631061939052639591859265985395606310956285b1a0418521926061506152605282b121505310
private theorem box17606_9_gram20_checked : box17606_9_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram20_run (by decide +kernel)

def box17606_9_gram18 : Tree 12 := .split 3 0x9460b1544051 0 5 (140016987361936) box17606_9_gram19 box17606_9_gram20
private theorem box17606_9_gram18_checked : box17606_9_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram18_run box17606_9_gram18_left_eq box17606_9_gram18_right_eq box17606_9_gram19_checked box17606_9_gram20_checked

private def box17606_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram17_right.bind (run row17606Orientation.signs 19 0x9560213032102154425395434321213032102154946042502130432032102154b05440515310))).map Grid.toRows)
private def box17606_9_gram21_run0 : Option (Grid 12) := box17606_9_gram21_run0Rows.map Grid.ofRows
private theorem box17606_9_gram21_run0_eq : (box17606_9_gram17_right.bind (run row17606Orientation.signs 19 0x9560213032102154425395434321213032102154946042502130432032102154b05440515310)) = box17606_9_gram21_run0 := by decide +kernel

private theorem box17606_9_gram21_run : box17606_9_gram17_right.bind (run row17606Orientation.signs 19 0x9560213032102154425395434321213032102154946042502130432032102154b05440515310) = box17606_9_gram21_run0 :=
  box17606_9_gram21_run0_eq

private def box17606_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram21_run0 0 0 1 5 (184993823925872) false).map Grid.toRows)
private def box17606_9_gram21_left : Option (Grid 12) := box17606_9_gram21_leftRows.map Grid.ofRows
private theorem box17606_9_gram21_left_eq : splitChild? row17606Orientation.signs box17606_9_gram21_run0 0 0 1 5 (184993823925872) false = box17606_9_gram21_left := by decide +kernel

private def box17606_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram21_run0 0 0 1 5 (184993823925872) true).map Grid.toRows)
private def box17606_9_gram21_right : Option (Grid 12) := box17606_9_gram21_rightRows.map Grid.ofRows
private theorem box17606_9_gram21_right_eq : splitChild? row17606Orientation.signs box17606_9_gram21_run0 0 0 1 5 (184993823925872) true = box17606_9_gram21_right := by decide +kernel

private def box17606_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram21_left.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642614242b180b1845184b521548693b0839853b04285b163408532803282b142b1b32143212130321061b5b354b154215442536352615240514321213053103210))).map Grid.toRows)
private def box17606_9_gram22_run0 : Option (Grid 12) := box17606_9_gram22_run0Rows.map Grid.ofRows
private theorem box17606_9_gram22_run0_eq : (box17606_9_gram21_left.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642614242b180b1845184b521548693b0839853b04285b163408532803282b142b1b32143212130321061b5b354b154215442536352615240514321213053103210)) = box17606_9_gram22_run0 := by decide +kernel

private def box17606_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram22_run0.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642))).map Grid.toRows)
private def box17606_9_gram22_run32 : Option (Grid 12) := box17606_9_gram22_run32Rows.map Grid.ofRows
private theorem box17606_9_gram22_run32_eq : (box17606_9_gram22_run0.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642)) = box17606_9_gram22_run32 := by decide +kernel

private def box17606_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram22_run32.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b68184618690986086903240))).map Grid.toRows)
private def box17606_9_gram22_run64 : Option (Grid 12) := box17606_9_gram22_run64Rows.map Grid.ofRows
private theorem box17606_9_gram22_run64_eq : (box17606_9_gram22_run32.bind (run row17606Orientation.signs 32 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b68184618690986086903240)) = box17606_9_gram22_run64 := by decide +kernel

private def box17606_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram22_run64.bind (run row17606Orientation.signs 1 0x9586))).map Grid.toRows)
private def box17606_9_gram22_run96 : Option (Grid 12) := box17606_9_gram22_run96Rows.map Grid.ofRows
private theorem box17606_9_gram22_run96_eq : (box17606_9_gram22_run64.bind (run row17606Orientation.signs 1 0x9586)) = box17606_9_gram22_run96 := by decide +kernel

private theorem box17606_9_gram22_run : box17606_9_gram21_left.bind (run row17606Orientation.signs 97 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642614242b180b1845184b521548693b0839853b04285b163408532803282b142b1b32143212130321061b5b354b154215442536352615240514321213053103210) = box17606_9_gram22_run96 :=
  run_from_eq row17606Orientation.signs 32 65 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642614242b180b1845184b521548693b0839853b04285b163408532803282b142b1b32143212130321061b5b354b154215442536352615240514321213053103210 box17606_9_gram22_run0_eq (run_from_eq row17606Orientation.signs 32 33 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642 box17606_9_gram22_run32_eq (run_from_eq row17606Orientation.signs 32 1 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b68184618690986086903240 box17606_9_gram22_run64_eq (box17606_9_gram22_run96_eq)))

private def box17606_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram22_run96 0 0 0 5 (140016987361936) false).map Grid.toRows)
private def box17606_9_gram22_left : Option (Grid 12) := box17606_9_gram22_leftRows.map Grid.ofRows
private theorem box17606_9_gram22_left_eq : splitChild? row17606Orientation.signs box17606_9_gram22_run96 0 0 0 5 (140016987361936) false = box17606_9_gram22_left := by decide +kernel

private def box17606_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_9_gram22_run96 0 0 0 5 (140016987361936) true).map Grid.toRows)
private def box17606_9_gram22_right : Option (Grid 12) := box17606_9_gram22_rightRows.map Grid.ofRows
private theorem box17606_9_gram22_right_eq : splitChild? row17606Orientation.signs box17606_9_gram22_run96 0 0 0 5 (140016987361936) true = box17606_9_gram22_right := by decide +kernel

private def box17606_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram22_left.bind (run row17606Orientation.signs 24 0xa593a54343a2a34242b143219560213053203210a287a895a3959853a243605285b182b142b143219560215021305310))).map Grid.toRows)
private def box17606_9_gram23_run0 : Option (Grid 12) := box17606_9_gram23_run0Rows.map Grid.ofRows
private theorem box17606_9_gram23_run0_eq : (box17606_9_gram22_left.bind (run row17606Orientation.signs 24 0xa593a54343a2a34242b143219560213053203210a287a895a3959853a243605285b182b142b143219560215021305310)) = box17606_9_gram23_run0 := by decide +kernel

private theorem box17606_9_gram23_run : box17606_9_gram22_left.bind (run row17606Orientation.signs 24 0xa593a54343a2a34242b143219560213053203210a287a895a3959853a243605285b182b142b143219560215021305310) = box17606_9_gram23_run0 :=
  box17606_9_gram23_run0_eq

def box17606_9_gram23 : Tree 12 := .close 24 0xa593a54343a2a34242b143219560213053203210a287a895a3959853a243605285b182b142b143219560215021305310
private theorem box17606_9_gram23_checked : box17606_9_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box17606_9_gram23_run (by decide +kernel)

private def box17606_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram22_right.bind (run row17606Orientation.signs 32 0xa34242b143212130321021b882a7a287328773a5a895a395215498534253a243753285b182b143219560324021303210a395a3857385a87581542154a8534253905260524052753285b15310))).map Grid.toRows)
private def box17606_9_gram24_run0 : Option (Grid 12) := box17606_9_gram24_run0Rows.map Grid.ofRows
private theorem box17606_9_gram24_run0_eq : (box17606_9_gram22_right.bind (run row17606Orientation.signs 32 0xa34242b143212130321021b882a7a287328773a5a895a395215498534253a243753285b182b143219560324021303210a395a3857385a87581542154a8534253905260524052753285b15310)) = box17606_9_gram24_run0 := by decide +kernel

private def box17606_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram24_run0.bind (run row17606Orientation.signs 6 0xa34242b143212130321021b8))).map Grid.toRows)
private def box17606_9_gram24_run32 : Option (Grid 12) := box17606_9_gram24_run32Rows.map Grid.ofRows
private theorem box17606_9_gram24_run32_eq : (box17606_9_gram24_run0.bind (run row17606Orientation.signs 6 0xa34242b143212130321021b8)) = box17606_9_gram24_run32 := by decide +kernel

private theorem box17606_9_gram24_run : box17606_9_gram22_right.bind (run row17606Orientation.signs 38 0xa34242b143212130321021b882a7a287328773a5a895a395215498534253a243753285b182b143219560324021303210a395a3857385a87581542154a8534253905260524052753285b15310) = box17606_9_gram24_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0xa34242b143212130321021b882a7a287328773a5a895a395215498534253a243753285b182b143219560324021303210a395a3857385a87581542154a8534253905260524052753285b15310 box17606_9_gram24_run0_eq (box17606_9_gram24_run32_eq)

def box17606_9_gram24 : Tree 12 := .close 38 0xa34242b143212130321021b882a7a287328773a5a895a395215498534253a243753285b182b143219560324021303210a395a3857385a87581542154a8534253905260524052753285b15310
private theorem box17606_9_gram24_checked : box17606_9_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram24_run (by decide +kernel)

def box17606_9_gram22 : Tree 12 := .split 97 0x958684b5a39573859265815485b1846186903240958684b5806481546142753285b142b184614321213084b564b573858154215485b1b6818461869098608690324084b580648154985385b18461958684b564b581549853614285b142b1b681815485b1846143218690213084b58064815486b185b1b68184518690324081548642614242b180b1845184b521548693b0839853b04285b163408532803282b142b1b32143212130321061b5b354b154215442536352615240514321213053103210 0 5 (140016987361936) box17606_9_gram23 box17606_9_gram24
private theorem box17606_9_gram22_checked : box17606_9_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram22_run box17606_9_gram22_left_eq box17606_9_gram22_right_eq box17606_9_gram23_checked box17606_9_gram24_checked

private def box17606_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_9_gram21_right.bind (run row17606Orientation.signs 17 0x532121303210539621b4634242b143212130321021b4b15442534321213053103210))).map Grid.toRows)
private def box17606_9_gram25_run0 : Option (Grid 12) := box17606_9_gram25_run0Rows.map Grid.ofRows
private theorem box17606_9_gram25_run0_eq : (box17606_9_gram21_right.bind (run row17606Orientation.signs 17 0x532121303210539621b4634242b143212130321021b4b15442534321213053103210)) = box17606_9_gram25_run0 := by decide +kernel

private theorem box17606_9_gram25_run : box17606_9_gram21_right.bind (run row17606Orientation.signs 17 0x532121303210539621b4634242b143212130321021b4b15442534321213053103210) = box17606_9_gram25_run0 :=
  box17606_9_gram25_run0_eq

def box17606_9_gram25 : Tree 12 := .close 17 0x532121303210539621b4634242b143212130321021b4b15442534321213053103210
private theorem box17606_9_gram25_checked : box17606_9_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box17606_9_gram25_run (by decide +kernel)

def box17606_9_gram21 : Tree 12 := .split 19 0x9560213032102154425395434321213032102154946042502130432032102154b05440515310 1 5 (184993823925872) box17606_9_gram22 box17606_9_gram25
private theorem box17606_9_gram21_checked : box17606_9_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram21_run box17606_9_gram21_left_eq box17606_9_gram21_right_eq box17606_9_gram22_checked box17606_9_gram25_checked

def box17606_9_gram17 : Tree 12 := .split 1 0x6052 1 5 (162505405643904) box17606_9_gram18 box17606_9_gram21
theorem box17606_9_gram17_checked : box17606_9_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_9_gram17_run box17606_9_gram17_left_eq box17606_9_gram17_right_eq box17606_9_gram18_checked box17606_9_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
