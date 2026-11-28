module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

/-! # Gram checks for row 17606 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram22_left.bind (run row17606Orientation.signs 2 0xb0546052))).map Grid.toRows)
private def box17606_13_gram23_run0 : Option (Grid 12) := box17606_13_gram23_run0Rows.map Grid.ofRows
private theorem box17606_13_gram23_run0_eq : (box17606_13_gram22_left.bind (run row17606Orientation.signs 2 0xb0546052)) = box17606_13_gram23_run0 := by decide +kernel

private theorem box17606_13_gram23_run : box17606_13_gram22_left.bind (run row17606Orientation.signs 2 0xb0546052) = box17606_13_gram23_run0 :=
  box17606_13_gram23_run0_eq

private def box17606_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram23_run0 0 0 1 5 (164640929912196) false).map Grid.toRows)
private def box17606_13_gram23_left : Option (Grid 12) := box17606_13_gram23_leftRows.map Grid.ofRows
private theorem box17606_13_gram23_left_eq : splitChild? row17606Orientation.signs box17606_13_gram23_run0 0 0 1 5 (164640929912196) false = box17606_13_gram23_left := by decide +kernel

private def box17606_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram23_run0 0 0 1 5 (164640929912196) true).map Grid.toRows)
private def box17606_13_gram23_right : Option (Grid 12) := box17606_13_gram23_rightRows.map Grid.ofRows
private theorem box17606_13_gram23_right_eq : splitChild? row17606Orientation.signs box17606_13_gram23_run0 0 0 1 5 (164640929912196) true = box17606_13_gram23_right := by decide +kernel

private def box17606_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram23_left.bind (run row17606Orientation.signs 1 0xb154))).map Grid.toRows)
private def box17606_13_gram24_run0 : Option (Grid 12) := box17606_13_gram24_run0Rows.map Grid.ofRows
private theorem box17606_13_gram24_run0_eq : (box17606_13_gram23_left.bind (run row17606Orientation.signs 1 0xb154)) = box17606_13_gram24_run0 := by decide +kernel

private theorem box17606_13_gram24_run : box17606_13_gram23_left.bind (run row17606Orientation.signs 1 0xb154) = box17606_13_gram24_run0 :=
  box17606_13_gram24_run0_eq

private def box17606_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram24_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
private def box17606_13_gram24_left : Option (Grid 12) := box17606_13_gram24_leftRows.map Grid.ofRows
private theorem box17606_13_gram24_left_eq : splitChild? row17606Orientation.signs box17606_13_gram24_run0 0 0 0 5 (142481401950508) false = box17606_13_gram24_left := by decide +kernel

private def box17606_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram24_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
private def box17606_13_gram24_right : Option (Grid 12) := box17606_13_gram24_rightRows.map Grid.ofRows
private theorem box17606_13_gram24_right_eq : splitChild? row17606Orientation.signs box17606_13_gram24_run0 0 0 0 5 (142481401950508) true = box17606_13_gram24_right := by decide +kernel

private def box17606_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram24_left.bind (run row17606Orientation.signs 26 0x90529265956090522130321092659560213032109052926595609052926595609052926595609562a0419260605282b140512150))).map Grid.toRows)
private def box17606_13_gram25_run0 : Option (Grid 12) := box17606_13_gram25_run0Rows.map Grid.ofRows
private theorem box17606_13_gram25_run0_eq : (box17606_13_gram24_left.bind (run row17606Orientation.signs 26 0x90529265956090522130321092659560213032109052926595609052926595609052926595609562a0419260605282b140512150)) = box17606_13_gram25_run0 := by decide +kernel

private theorem box17606_13_gram25_run : box17606_13_gram24_left.bind (run row17606Orientation.signs 26 0x90529265956090522130321092659560213032109052926595609052926595609052926595609562a0419260605282b140512150) = box17606_13_gram25_run0 :=
  box17606_13_gram25_run0_eq

private def box17606_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram25_run0 0 0 1 5 (142481401950508) false).map Grid.toRows)
private def box17606_13_gram25_left : Option (Grid 12) := box17606_13_gram25_leftRows.map Grid.ofRows
private theorem box17606_13_gram25_left_eq : splitChild? row17606Orientation.signs box17606_13_gram25_run0 0 0 1 5 (142481401950508) false = box17606_13_gram25_left := by decide +kernel

private def box17606_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram25_run0 0 0 1 5 (142481401950508) true).map Grid.toRows)
private def box17606_13_gram25_right : Option (Grid 12) := box17606_13_gram25_rightRows.map Grid.ofRows
private theorem box17606_13_gram25_right_eq : splitChild? row17606Orientation.signs box17606_13_gram25_run0 0 0 1 5 (142481401950508) true = box17606_13_gram25_right := by decide +kernel

private def box17606_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram25_left.bind (run row17606Orientation.signs 32 0xa154a562a690a287a185a875a243a052753285b182b132408130a2878095738542a3a8539853a24385b182b143213210a287a895a395a095b154985385b182b142514051852121505310))).map Grid.toRows)
private def box17606_13_gram26_run0 : Option (Grid 12) := box17606_13_gram26_run0Rows.map Grid.ofRows
private theorem box17606_13_gram26_run0_eq : (box17606_13_gram25_left.bind (run row17606Orientation.signs 32 0xa154a562a690a287a185a875a243a052753285b182b132408130a2878095738542a3a8539853a24385b182b143213210a287a895a395a095b154985385b182b142514051852121505310)) = box17606_13_gram26_run0 := by decide +kernel

private def box17606_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram26_run0.bind (run row17606Orientation.signs 5 0xa154a562a690a287a185))).map Grid.toRows)
private def box17606_13_gram26_run32 : Option (Grid 12) := box17606_13_gram26_run32Rows.map Grid.ofRows
private theorem box17606_13_gram26_run32_eq : (box17606_13_gram26_run0.bind (run row17606Orientation.signs 5 0xa154a562a690a287a185)) = box17606_13_gram26_run32 := by decide +kernel

private theorem box17606_13_gram26_run : box17606_13_gram25_left.bind (run row17606Orientation.signs 37 0xa154a562a690a287a185a875a243a052753285b182b132408130a2878095738542a3a8539853a24385b182b143213210a287a895a395a095b154985385b182b142514051852121505310) = box17606_13_gram26_run32 :=
  run_from_eq row17606Orientation.signs 32 5 0xa154a562a690a287a185a875a243a052753285b182b132408130a2878095738542a3a8539853a24385b182b143213210a287a895a395a095b154985385b182b142514051852121505310 box17606_13_gram26_run0_eq (box17606_13_gram26_run32_eq)

def box17606_13_gram26 : Tree 12 := .close 37 0xa154a562a690a287a185a875a243a052753285b182b132408130a2878095738542a3a8539853a24385b182b143213210a287a895a395a095b154985385b182b142514051852121505310
private theorem box17606_13_gram26_checked : box17606_13_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram26_run (by decide +kernel)

private def box17606_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram25_right.bind (run row17606Orientation.signs 32 0xa054a543a043a562a0524052a34242514321a69021303210a287215442a3a853a543a243a05282b14251432121303210a287a395a853a543a24385b182b14251432121303210a395a095b154853242514051956021505310))).map Grid.toRows)
private def box17606_13_gram27_run0 : Option (Grid 12) := box17606_13_gram27_run0Rows.map Grid.ofRows
private theorem box17606_13_gram27_run0_eq : (box17606_13_gram25_right.bind (run row17606Orientation.signs 32 0xa054a543a043a562a0524052a34242514321a69021303210a287215442a3a853a543a243a05282b14251432121303210a287a395a853a543a24385b182b14251432121303210a395a095b154853242514051956021505310)) = box17606_13_gram27_run0 := by decide +kernel

private def box17606_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram27_run0.bind (run row17606Orientation.signs 12 0xa054a543a043a562a0524052a34242514321a69021303210))).map Grid.toRows)
private def box17606_13_gram27_run32 : Option (Grid 12) := box17606_13_gram27_run32Rows.map Grid.ofRows
private theorem box17606_13_gram27_run32_eq : (box17606_13_gram27_run0.bind (run row17606Orientation.signs 12 0xa054a543a043a562a0524052a34242514321a69021303210)) = box17606_13_gram27_run32 := by decide +kernel

private theorem box17606_13_gram27_run : box17606_13_gram25_right.bind (run row17606Orientation.signs 44 0xa054a543a043a562a0524052a34242514321a69021303210a287215442a3a853a543a243a05282b14251432121303210a287a395a853a543a24385b182b14251432121303210a395a095b154853242514051956021505310) = box17606_13_gram27_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0xa054a543a043a562a0524052a34242514321a69021303210a287215442a3a853a543a243a05282b14251432121303210a287a395a853a543a24385b182b14251432121303210a395a095b154853242514051956021505310 box17606_13_gram27_run0_eq (box17606_13_gram27_run32_eq)

def box17606_13_gram27 : Tree 12 := .close 44 0xa054a543a043a562a0524052a34242514321a69021303210a287215442a3a853a543a243a05282b14251432121303210a287a395a853a543a24385b182b14251432121303210a395a095b154853242514051956021505310
private theorem box17606_13_gram27_checked : box17606_13_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram27_run (by decide +kernel)

def box17606_13_gram25 : Tree 12 := .split 26 0x90529265956090522130321092659560213032109052926595609052926595609052926595609562a0419260605282b140512150 1 5 (142481401950508) box17606_13_gram26 box17606_13_gram27
private theorem box17606_13_gram25_checked : box17606_13_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram25_run box17606_13_gram25_left_eq box17606_13_gram25_right_eq box17606_13_gram26_checked box17606_13_gram27_checked

private def box17606_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150))).map Grid.toRows)
private def box17606_13_gram28_run0 : Option (Grid 12) := box17606_13_gram28_run0Rows.map Grid.ofRows
private theorem box17606_13_gram28_run0_eq : (box17606_13_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150)) = box17606_13_gram28_run0 := by decide +kernel

private theorem box17606_13_gram28_run : box17606_13_gram24_right.bind (run row17606Orientation.signs 5 0x9460605282b140512150) = box17606_13_gram28_run0 :=
  box17606_13_gram28_run0_eq

private def box17606_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram28_run0 0 0 1 5 (142481401950508) false).map Grid.toRows)
private def box17606_13_gram28_left : Option (Grid 12) := box17606_13_gram28_leftRows.map Grid.ofRows
private theorem box17606_13_gram28_left_eq : splitChild? row17606Orientation.signs box17606_13_gram28_run0 0 0 1 5 (142481401950508) false = box17606_13_gram28_left := by decide +kernel

private def box17606_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram28_run0 0 0 1 5 (142481401950508) true).map Grid.toRows)
private def box17606_13_gram28_right : Option (Grid 12) := box17606_13_gram28_rightRows.map Grid.ofRows
private theorem box17606_13_gram28_right_eq : splitChild? row17606Orientation.signs box17606_13_gram28_run0 0 0 1 5 (142481401950508) true = box17606_13_gram28_right := by decide +kernel

private def box17606_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram28_left.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b9414031432186909460425091859265815461938093b98391839853865263524031b3214321956042506340324084b582658693954385b182b1b05140314321634032404310b154615242514051852121505310))).map Grid.toRows)
private def box17606_13_gram29_run0 : Option (Grid 12) := box17606_13_gram29_run0Rows.map Grid.ofRows
private theorem box17606_13_gram29_run0_eq : (box17606_13_gram28_left.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b9414031432186909460425091859265815461938093b98391839853865263524031b3214321956042506340324084b582658693954385b182b1b05140314321634032404310b154615242514051852121505310)) = box17606_13_gram29_run0 := by decide +kernel

private def box17606_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram29_run0.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b941403143218690946042509185926581546193))).map Grid.toRows)
private def box17606_13_gram29_run32 : Option (Grid 12) := box17606_13_gram29_run32Rows.map Grid.ofRows
private theorem box17606_13_gram29_run32_eq : (box17606_13_gram29_run0.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b941403143218690946042509185926581546193)) = box17606_13_gram29_run32 := by decide +kernel

private def box17606_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram29_run32.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b098))).map Grid.toRows)
private def box17606_13_gram29_run64 : Option (Grid 12) := box17606_13_gram29_run64Rows.map Grid.ofRows
private theorem box17606_13_gram29_run64_eq : (box17606_13_gram29_run32.bind (run row17606Orientation.signs 32 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b098)) = box17606_13_gram29_run64 := by decide +kernel

private def box17606_13_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram29_run64.bind (run row17606Orientation.signs 2 0xa054a562))).map Grid.toRows)
private def box17606_13_gram29_run96 : Option (Grid 12) := box17606_13_gram29_run96Rows.map Grid.ofRows
private theorem box17606_13_gram29_run96_eq : (box17606_13_gram29_run64.bind (run row17606Orientation.signs 2 0xa054a562)) = box17606_13_gram29_run96 := by decide +kernel

private theorem box17606_13_gram29_run : box17606_13_gram28_left.bind (run row17606Orientation.signs 98 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b9414031432186909460425091859265815461938093b98391839853865263524031b3214321956042506340324084b582658693954385b182b1b05140314321634032404310b154615242514051852121505310) = box17606_13_gram29_run96 :=
  run_from_eq row17606Orientation.signs 32 66 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b9414031432186909460425091859265815461938093b98391839853865263524031b3214321956042506340324084b582658693954385b182b1b05140314321634032404310b154615242514051852121505310 box17606_13_gram29_run0_eq (run_from_eq row17606Orientation.signs 32 34 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b941403143218690946042509185926581546193 box17606_13_gram29_run32_eq (run_from_eq row17606Orientation.signs 32 2 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b098 box17606_13_gram29_run64_eq (box17606_13_gram29_run96_eq)))

def box17606_13_gram29 : Tree 12 := .close 98 0xa054a562a690a64040a9a287a095a853a543a243a05240314321956094603240a28764b542b5a395a095b265a853a543a243905285b182b140314321b690b9603240b09842b5a3958095b265926581549853b98140314321b690b96095604250324084b591859853905285b1b981b681b9414031432186909460425091859265815461938093b98391839853865263524031b3214321956042506340324084b582658693954385b182b1b05140314321634032404310b154615242514051852121505310
private theorem box17606_13_gram29_checked : box17606_13_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram29_run (by decide +kernel)

private def box17606_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram28_right.bind (run row17606Orientation.signs 32 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321324084b5a395738592654253753285b143219560324073858154425390524321324084b5926585b143219560954032404310b15442514051a041852121505310))).map Grid.toRows)
private def box17606_13_gram30_run0 : Option (Grid 12) := box17606_13_gram30_run0Rows.map Grid.ofRows
private theorem box17606_13_gram30_run0_eq : (box17606_13_gram28_right.bind (run row17606Orientation.signs 32 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321324084b5a395738592654253753285b143219560324073858154425390524321324084b5926585b143219560954032404310b15442514051a041852121505310)) = box17606_13_gram30_run0 := by decide +kernel

private def box17606_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram30_run0.bind (run row17606Orientation.signs 32 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321))).map Grid.toRows)
private def box17606_13_gram30_run32 : Option (Grid 12) := box17606_13_gram30_run32Rows.map Grid.ofRows
private theorem box17606_13_gram30_run32_eq : (box17606_13_gram30_run0.bind (run row17606Orientation.signs 32 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321)) = box17606_13_gram30_run32 := by decide +kernel

private def box17606_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram30_run32.bind (run row17606Orientation.signs 24 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a853))).map Grid.toRows)
private def box17606_13_gram30_run64 : Option (Grid 12) := box17606_13_gram30_run64Rows.map Grid.ofRows
private theorem box17606_13_gram30_run64_eq : (box17606_13_gram30_run32.bind (run row17606Orientation.signs 24 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a853)) = box17606_13_gram30_run64 := by decide +kernel

private theorem box17606_13_gram30_run : box17606_13_gram28_right.bind (run row17606Orientation.signs 88 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321324084b5a395738592654253753285b143219560324073858154425390524321324084b5926585b143219560954032404310b15442514051a041852121505310) = box17606_13_gram30_run64 :=
  run_from_eq row17606Orientation.signs 32 56 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321324084b5a395738592654253753285b143219560324073858154425390524321324084b5926585b143219560954032404310b15442514051a041852121505310 box17606_13_gram30_run0_eq (run_from_eq row17606Orientation.signs 32 24 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321 box17606_13_gram30_run32_eq (box17606_13_gram30_run64_eq))

def box17606_13_gram30 : Tree 12 := .close 88 0xa354a562a6524321a690a287a395a37542a3a853a543a243a05285b182b143219560a287a395a0957385a3758154a8534253a543a24390527532324084b573a5a395a3857385a87592654253a543753285b182b1432195603240a395a3857385a8758154a8534253a543905275324321324084b5a395738592654253753285b143219560324073858154425390524321324084b5926585b143219560954032404310b15442514051a041852121505310
private theorem box17606_13_gram30_checked : box17606_13_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram30_run (by decide +kernel)

def box17606_13_gram28 : Tree 12 := .split 5 0x9460605282b140512150 1 5 (142481401950508) box17606_13_gram29 box17606_13_gram30
private theorem box17606_13_gram28_checked : box17606_13_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram28_run box17606_13_gram28_left_eq box17606_13_gram28_right_eq box17606_13_gram29_checked box17606_13_gram30_checked

def box17606_13_gram24 : Tree 12 := .split 1 0xb154 0 5 (142481401950508) box17606_13_gram25 box17606_13_gram28
private theorem box17606_13_gram24_checked : box17606_13_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram24_run box17606_13_gram24_left_eq box17606_13_gram24_right_eq box17606_13_gram25_checked box17606_13_gram28_checked

private def box17606_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram23_right.bind (run row17606Orientation.signs 30 0x215442534321213053203210215442534321213053203210215442539543432121304253321021544321946042502130432032102154405121505310))).map Grid.toRows)
private def box17606_13_gram31_run0 : Option (Grid 12) := box17606_13_gram31_run0Rows.map Grid.ofRows
private theorem box17606_13_gram31_run0_eq : (box17606_13_gram23_right.bind (run row17606Orientation.signs 30 0x215442534321213053203210215442534321213053203210215442539543432121304253321021544321946042502130432032102154405121505310)) = box17606_13_gram31_run0 := by decide +kernel

private theorem box17606_13_gram31_run : box17606_13_gram23_right.bind (run row17606Orientation.signs 30 0x215442534321213053203210215442534321213053203210215442539543432121304253321021544321946042502130432032102154405121505310) = box17606_13_gram31_run0 :=
  box17606_13_gram31_run0_eq

private def box17606_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram31_run0 0 0 1 5 (186800457873884) false).map Grid.toRows)
private def box17606_13_gram31_left : Option (Grid 12) := box17606_13_gram31_leftRows.map Grid.ofRows
private theorem box17606_13_gram31_left_eq : splitChild? row17606Orientation.signs box17606_13_gram31_run0 0 0 1 5 (186800457873884) false = box17606_13_gram31_left := by decide +kernel

private def box17606_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram31_run0 0 0 1 5 (186800457873884) true).map Grid.toRows)
private def box17606_13_gram31_right : Option (Grid 12) := box17606_13_gram31_rightRows.map Grid.ofRows
private theorem box17606_13_gram31_right_eq : splitChild? row17606Orientation.signs box17606_13_gram31_run0 0 0 1 5 (186800457873884) true = box17606_13_gram31_right := by decide +kernel

private def box17606_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram31_left.bind (run row17606Orientation.signs 21 0x21303210215482b142b1213032102154213032104253432121303210b154215442534321213053103210))).map Grid.toRows)
private def box17606_13_gram32_run0 : Option (Grid 12) := box17606_13_gram32_run0Rows.map Grid.ofRows
private theorem box17606_13_gram32_run0_eq : (box17606_13_gram31_left.bind (run row17606Orientation.signs 21 0x21303210215482b142b1213032102154213032104253432121303210b154215442534321213053103210)) = box17606_13_gram32_run0 := by decide +kernel

private theorem box17606_13_gram32_run : box17606_13_gram31_left.bind (run row17606Orientation.signs 21 0x21303210215482b142b1213032102154213032104253432121303210b154215442534321213053103210) = box17606_13_gram32_run0 :=
  box17606_13_gram32_run0_eq

private def box17606_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram32_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
private def box17606_13_gram32_left : Option (Grid 12) := box17606_13_gram32_leftRows.map Grid.ofRows
private theorem box17606_13_gram32_left_eq : splitChild? row17606Orientation.signs box17606_13_gram32_run0 0 0 0 5 (142481401950508) false = box17606_13_gram32_left := by decide +kernel

private def box17606_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram32_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
private def box17606_13_gram32_right : Option (Grid 12) := box17606_13_gram32_rightRows.map Grid.ofRows
private theorem box17606_13_gram32_right_eq : splitChild? row17606Orientation.signs box17606_13_gram32_run0 0 0 0 5 (142481401950508) true = box17606_13_gram32_right := by decide +kernel

private def box17606_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram32_left.bind (run row17606Orientation.signs 32 0xa2939253a243a34242515120321021b882a7a287a395a853a543a2434321213053203210a39592654253a54385b182b143219560213053203210a39560528532956021505310))).map Grid.toRows)
private def box17606_13_gram33_run0 : Option (Grid 12) := box17606_13_gram33_run0Rows.map Grid.ofRows
private theorem box17606_13_gram33_run0_eq : (box17606_13_gram32_left.bind (run row17606Orientation.signs 32 0xa2939253a243a34242515120321021b882a7a287a395a853a543a2434321213053203210a39592654253a54385b182b143219560213053203210a39560528532956021505310)) = box17606_13_gram33_run0 := by decide +kernel

private def box17606_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram33_run0.bind (run row17606Orientation.signs 3 0xa2939253a243))).map Grid.toRows)
private def box17606_13_gram33_run32 : Option (Grid 12) := box17606_13_gram33_run32Rows.map Grid.ofRows
private theorem box17606_13_gram33_run32_eq : (box17606_13_gram33_run0.bind (run row17606Orientation.signs 3 0xa2939253a243)) = box17606_13_gram33_run32 := by decide +kernel

private theorem box17606_13_gram33_run : box17606_13_gram32_left.bind (run row17606Orientation.signs 35 0xa2939253a243a34242515120321021b882a7a287a395a853a543a2434321213053203210a39592654253a54385b182b143219560213053203210a39560528532956021505310) = box17606_13_gram33_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0xa2939253a243a34242515120321021b882a7a287a395a853a543a2434321213053203210a39592654253a54385b182b143219560213053203210a39560528532956021505310 box17606_13_gram33_run0_eq (box17606_13_gram33_run32_eq)

def box17606_13_gram33 : Tree 12 := .close 35 0xa2939253a243a34242515120321021b882a7a287a395a853a543a2434321213053203210a39592654253a54385b182b143219560213053203210a39560528532956021505310
private theorem box17606_13_gram33_checked : box17606_13_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram33_run (by decide +kernel)

private def box17606_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram32_right.bind (run row17606Orientation.signs 27 0xa3957385905253969265639095609052926595609052926595609052926595609052926585b195603210215442536352605285325310))).map Grid.toRows)
private def box17606_13_gram34_run0 : Option (Grid 12) := box17606_13_gram34_run0Rows.map Grid.ofRows
private theorem box17606_13_gram34_run0_eq : (box17606_13_gram32_right.bind (run row17606Orientation.signs 27 0xa3957385905253969265639095609052926595609052926595609052926595609052926585b195603210215442536352605285325310)) = box17606_13_gram34_run0 := by decide +kernel

private theorem box17606_13_gram34_run : box17606_13_gram32_right.bind (run row17606Orientation.signs 27 0xa3957385905253969265639095609052926595609052926595609052926595609052926585b195603210215442536352605285325310) = box17606_13_gram34_run0 :=
  box17606_13_gram34_run0_eq

private def box17606_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram34_run0 0 0 0 5 (153561165931352) false).map Grid.toRows)
private def box17606_13_gram34_left : Option (Grid 12) := box17606_13_gram34_leftRows.map Grid.ofRows
private theorem box17606_13_gram34_left_eq : splitChild? row17606Orientation.signs box17606_13_gram34_run0 0 0 0 5 (153561165931352) false = box17606_13_gram34_left := by decide +kernel

private def box17606_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram34_run0 0 0 0 5 (153561165931352) true).map Grid.toRows)
private def box17606_13_gram34_right : Option (Grid 12) := box17606_13_gram34_rightRows.map Grid.ofRows
private theorem box17606_13_gram34_right_eq : splitChild? row17606Orientation.signs box17606_13_gram34_run0 0 0 0 5 (153561165931352) true = box17606_13_gram34_right := by decide +kernel

private def box17606_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram34_left.bind (run row17606Orientation.signs 20 0x328773a5a395a543753282b14321956021303210a3957385a5436052753243219560215021305310))).map Grid.toRows)
private def box17606_13_gram35_run0 : Option (Grid 12) := box17606_13_gram35_run0Rows.map Grid.ofRows
private theorem box17606_13_gram35_run0_eq : (box17606_13_gram34_left.bind (run row17606Orientation.signs 20 0x328773a5a395a543753282b14321956021303210a3957385a5436052753243219560215021305310)) = box17606_13_gram35_run0 := by decide +kernel

private theorem box17606_13_gram35_run : box17606_13_gram34_left.bind (run row17606Orientation.signs 20 0x328773a5a395a543753282b14321956021303210a3957385a5436052753243219560215021305310) = box17606_13_gram35_run0 :=
  box17606_13_gram35_run0_eq

def box17606_13_gram35 : Tree 12 := .close 20 0x328773a5a395a543753282b14321956021303210a3957385a5436052753243219560215021305310
private theorem box17606_13_gram35_checked : box17606_13_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram35_run (by decide +kernel)

private def box17606_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram34_right.bind (run row17606Orientation.signs 4 0x5296926092506052))).map Grid.toRows)
private def box17606_13_gram36_run0 : Option (Grid 12) := box17606_13_gram36_run0Rows.map Grid.ofRows
private theorem box17606_13_gram36_run0_eq : (box17606_13_gram34_right.bind (run row17606Orientation.signs 4 0x5296926092506052)) = box17606_13_gram36_run0 := by decide +kernel

private theorem box17606_13_gram36_run : box17606_13_gram34_right.bind (run row17606Orientation.signs 4 0x5296926092506052) = box17606_13_gram36_run0 :=
  box17606_13_gram36_run0_eq

def box17606_13_gram36 : Tree 12 := .close 4 0x5296926092506052
private theorem box17606_13_gram36_checked : box17606_13_gram36.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram36_run (by decide +kernel)

def box17606_13_gram34 : Tree 12 := .split 27 0xa3957385905253969265639095609052926595609052926595609052926595609052926585b195603210215442536352605285325310 0 5 (153561165931352) box17606_13_gram35 box17606_13_gram36
private theorem box17606_13_gram34_checked : box17606_13_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram34_run box17606_13_gram34_left_eq box17606_13_gram34_right_eq box17606_13_gram35_checked box17606_13_gram36_checked

def box17606_13_gram32 : Tree 12 := .split 21 0x21303210215482b142b1213032102154213032104253432121303210b154215442534321213053103210 0 5 (142481401950508) box17606_13_gram33 box17606_13_gram34
private theorem box17606_13_gram32_checked : box17606_13_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram32_run box17606_13_gram32_left_eq box17606_13_gram32_right_eq box17606_13_gram33_checked box17606_13_gram34_checked

private def box17606_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram31_right.bind (run row17606Orientation.signs 27 0xb38585b4b34284b18531842121303210539684b551b421b46342b1428532813282b142b15321432182302130321021b4b15442535310))).map Grid.toRows)
private def box17606_13_gram37_run0 : Option (Grid 12) := box17606_13_gram37_run0Rows.map Grid.ofRows
private theorem box17606_13_gram37_run0_eq : (box17606_13_gram31_right.bind (run row17606Orientation.signs 27 0xb38585b4b34284b18531842121303210539684b551b421b46342b1428532813282b142b15321432182302130321021b4b15442535310)) = box17606_13_gram37_run0 := by decide +kernel

private theorem box17606_13_gram37_run : box17606_13_gram31_right.bind (run row17606Orientation.signs 27 0xb38585b4b34284b18531842121303210539684b551b421b46342b1428532813282b142b15321432182302130321021b4b15442535310) = box17606_13_gram37_run0 :=
  box17606_13_gram37_run0_eq

def box17606_13_gram37 : Tree 12 := .close 27 0xb38585b4b34284b18531842121303210539684b551b421b46342b1428532813282b142b15321432182302130321021b4b15442535310
private theorem box17606_13_gram37_checked : box17606_13_gram37.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram37_run (by decide +kernel)

def box17606_13_gram31 : Tree 12 := .split 30 0x215442534321213053203210215442534321213053203210215442539543432121304253321021544321946042502130432032102154405121505310 1 5 (186800457873884) box17606_13_gram32 box17606_13_gram37
private theorem box17606_13_gram31_checked : box17606_13_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram31_run box17606_13_gram31_left_eq box17606_13_gram31_right_eq box17606_13_gram32_checked box17606_13_gram37_checked

def box17606_13_gram23 : Tree 12 := .split 2 0xb0546052 1 5 (164640929912196) box17606_13_gram24 box17606_13_gram31
theorem box17606_13_gram23_checked : box17606_13_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram23_run box17606_13_gram23_left_eq box17606_13_gram23_right_eq box17606_13_gram24_checked box17606_13_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
