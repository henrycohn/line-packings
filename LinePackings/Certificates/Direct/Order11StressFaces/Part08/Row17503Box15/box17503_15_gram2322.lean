module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2321_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_15_gram2322_run0 : Option (Grid 11) := box17503_15_gram2322_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2322_run0_eq : (box17503_15_gram2321_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_15_gram2322_run0 := by decide +kernel

private theorem box17503_15_gram2322_run : box17503_15_gram2321_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_15_gram2322_run0 :=
  box17503_15_gram2322_run0_eq

private def box17503_15_gram2322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2322_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2322_left : Option (Grid 11) := box17503_15_gram2322_leftRows.map Grid.ofRows
private theorem box17503_15_gram2322_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2322_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2322_left := by decide +kernel

private def box17503_15_gram2322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2322_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2322_right : Option (Grid 11) := box17503_15_gram2322_rightRows.map Grid.ofRows
private theorem box17503_15_gram2322_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2322_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2322_right := by decide +kernel

private theorem box17503_15_gram2323_run : box17503_15_gram2322_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2322_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2322_left

private def box17503_15_gram2323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2322_left 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2323_left : Option (Grid 11) := box17503_15_gram2323_leftRows.map Grid.ofRows
private theorem box17503_15_gram2323_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2322_left 0 0 1 8 (189161105121101) false = box17503_15_gram2323_left := by decide +kernel

private def box17503_15_gram2323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2322_left 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2323_right : Option (Grid 11) := box17503_15_gram2323_rightRows.map Grid.ofRows
private theorem box17503_15_gram2323_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2322_left 0 0 1 8 (189161105121101) true = box17503_15_gram2323_right := by decide +kernel

private def box17503_15_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2323_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031))).map Grid.toRows)
private def box17503_15_gram2324_run0 : Option (Grid 11) := box17503_15_gram2324_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2324_run0_eq : (box17503_15_gram2323_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031)) = box17503_15_gram2324_run0 := by decide +kernel

private theorem box17503_15_gram2324_run : box17503_15_gram2323_left.bind (run row17503Orientation.signs 5 0x938187a39183a3818031) = box17503_15_gram2324_run0 :=
  box17503_15_gram2324_run0_eq

private def box17503_15_gram2324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2324_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2324_left : Option (Grid 11) := box17503_15_gram2324_leftRows.map Grid.ofRows
private theorem box17503_15_gram2324_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2324_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2324_left := by decide +kernel

private def box17503_15_gram2324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2324_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2324_right : Option (Grid 11) := box17503_15_gram2324_rightRows.map Grid.ofRows
private theorem box17503_15_gram2324_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2324_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2324_right := by decide +kernel

private def box17503_15_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2324_left.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381a94153a851a89184918384a1a381))).map Grid.toRows)
private def box17503_15_gram2325_run0 : Option (Grid 11) := box17503_15_gram2325_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2325_run0_eq : (box17503_15_gram2324_left.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a14381a94153a851a89184918384a1a381)) = box17503_15_gram2325_run0 := by decide +kernel

private def box17503_15_gram2325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2325_run0.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a1))).map Grid.toRows)
private def box17503_15_gram2325_run8 : Option (Grid 11) := box17503_15_gram2325_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2325_run8_eq : (box17503_15_gram2325_run0.bind (run row17503Orientation.signs 8 0x918393a8a941213032549183425193a854a1)) = box17503_15_gram2325_run8 := by decide +kernel

private def box17503_15_gram2325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2325_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_15_gram2325_run16 : Option (Grid 11) := box17503_15_gram2325_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2325_run16_eq : (box17503_15_gram2325_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_15_gram2325_run16 := by decide +kernel

private theorem box17503_15_gram2325_run : box17503_15_gram2324_left.bind (run row17503Orientation.signs 17 0x918393a8a941213032549183425193a854a14381a94153a851a89184918384a1a381) = box17503_15_gram2325_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941213032549183425193a854a14381a94153a851a89184918384a1a381 box17503_15_gram2325_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941213032549183425193a854a1 box17503_15_gram2325_run8_eq (box17503_15_gram2325_run16_eq))

private def box17503_15_gram2325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2325_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2325_left : Option (Grid 11) := box17503_15_gram2325_leftRows.map Grid.ofRows
private theorem box17503_15_gram2325_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2325_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2325_left := by decide +kernel

private def box17503_15_gram2325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2325_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2325_right : Option (Grid 11) := box17503_15_gram2325_rightRows.map Grid.ofRows
private theorem box17503_15_gram2325_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2325_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2325_right := by decide +kernel

private def box17503_15_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2325_left.bind (run row17503Orientation.signs 8 0x42513240213093a8325454a192a14381a2514251a94151a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2326_run0 : Option (Grid 11) := box17503_15_gram2326_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2326_run0_eq : (box17503_15_gram2325_left.bind (run row17503Orientation.signs 8 0x42513240213093a8325454a192a14381a2514251a94151a884a140a1a381a081)) = box17503_15_gram2326_run0 := by decide +kernel

private def box17503_15_gram2326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2326_run0.bind (run row17503Orientation.signs 8 0x42513240213093a8325454a192a14381))).map Grid.toRows)
private def box17503_15_gram2326_run8 : Option (Grid 11) := box17503_15_gram2326_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2326_run8_eq : (box17503_15_gram2326_run0.bind (run row17503Orientation.signs 8 0x42513240213093a8325454a192a14381)) = box17503_15_gram2326_run8 := by decide +kernel

private theorem box17503_15_gram2326_run : box17503_15_gram2325_left.bind (run row17503Orientation.signs 16 0x42513240213093a8325454a192a14381a2514251a94151a884a140a1a381a081) = box17503_15_gram2326_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x42513240213093a8325454a192a14381a2514251a94151a884a140a1a381a081 box17503_15_gram2326_run0_eq (box17503_15_gram2326_run8_eq)

private def box17503_15_gram2326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2326_run8 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram2326_left : Option (Grid 11) := box17503_15_gram2326_leftRows.map Grid.ofRows
private theorem box17503_15_gram2326_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2326_run8 0 0 1 8 (183193870188513) false = box17503_15_gram2326_left := by decide +kernel

private def box17503_15_gram2326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2326_run8 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram2326_right : Option (Grid 11) := box17503_15_gram2326_rightRows.map Grid.ofRows
private theorem box17503_15_gram2326_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2326_run8 0 0 1 8 (183193870188513) true = box17503_15_gram2326_right := by decide +kernel

private def box17503_15_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2326_left.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251215097a875a851a890a870a850a87296918497a387a3a9439243a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2327_run0 : Option (Grid 11) := box17503_15_gram2327_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2327_run0_eq : (box17503_15_gram2326_left.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251215097a875a851a890a870a850a87296918497a387a3a9439243a3814381a0818031)) = box17503_15_gram2327_run0 := by decide +kernel

private def box17503_15_gram2327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2327_run0.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251215097a875a851a890a870a850a872969184))).map Grid.toRows)
private def box17503_15_gram2327_run8 : Option (Grid 11) := box17503_15_gram2327_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2327_run8_eq : (box17503_15_gram2327_run0.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251215097a875a851a890a870a850a872969184)) = box17503_15_gram2327_run8 := by decide +kernel

private def box17503_15_gram2327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2327_run8.bind (run row17503Orientation.signs 7 0x90766072976292a1a25172512150))).map Grid.toRows)
private def box17503_15_gram2327_run16 : Option (Grid 11) := box17503_15_gram2327_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2327_run16_eq : (box17503_15_gram2327_run8.bind (run row17503Orientation.signs 7 0x90766072976292a1a25172512150)) = box17503_15_gram2327_run16 := by decide +kernel

private theorem box17503_15_gram2327_run : box17503_15_gram2326_left.bind (run row17503Orientation.signs 23 0x90766072976292a1a2517251215097a875a851a890a870a850a87296918497a387a3a9439243a3814381a0818031) = box17503_15_gram2327_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90766072976292a1a2517251215097a875a851a890a870a850a87296918497a387a3a9439243a3814381a0818031 box17503_15_gram2327_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90766072976292a1a2517251215097a875a851a890a870a850a872969184 box17503_15_gram2327_run8_eq (box17503_15_gram2327_run16_eq))

def box17503_15_gram2327 : Tree 11 := .close 23 0x90766072976292a1a2517251215097a875a851a890a870a850a87296918497a387a3a9439243a3814381a0818031
private theorem box17503_15_gram2327_checked : box17503_15_gram2327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2326_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2327_run (by decide +kernel)

private def box17503_15_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2326_right.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a39183a943924384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2328_run0 : Option (Grid 11) := box17503_15_gram2328_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2328_run0_eq : (box17503_15_gram2326_right.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a39183a943924384a1a3814381a0818031)) = box17503_15_gram2328_run0 := by decide +kernel

private def box17503_15_gram2328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2328_run0.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a3))).map Grid.toRows)
private def box17503_15_gram2328_run8 : Option (Grid 11) := box17503_15_gram2328_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2328_run8_eq : (box17503_15_gram2328_run0.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a3)) = box17503_15_gram2328_run8 := by decide +kernel

private def box17503_15_gram2328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2328_run8.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_15_gram2328_run16 : Option (Grid 11) := box17503_15_gram2328_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2328_run16_eq : (box17503_15_gram2328_run8.bind (run row17503Orientation.signs 8 0x90766072976292a1a2517251a941215097a875a8)) = box17503_15_gram2328_run16 := by decide +kernel

private def box17503_15_gram2328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2328_run16.bind (run row17503Orientation.signs 2 0x90766072))).map Grid.toRows)
private def box17503_15_gram2328_run24 : Option (Grid 11) := box17503_15_gram2328_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2328_run24_eq : (box17503_15_gram2328_run16.bind (run row17503Orientation.signs 2 0x90766072)) = box17503_15_gram2328_run24 := by decide +kernel

private theorem box17503_15_gram2328_run : box17503_15_gram2326_right.bind (run row17503Orientation.signs 26 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a39183a943924384a1a3814381a0818031) = box17503_15_gram2328_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a39183a943924384a1a3814381a0818031 box17503_15_gram2328_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a3 box17503_15_gram2328_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90766072976292a1a2517251a941215097a875a8 box17503_15_gram2328_run16_eq (box17503_15_gram2328_run24_eq)))

def box17503_15_gram2328 : Tree 11 := .close 26 0x90766072976292a1a2517251a941215097a875a851a890a870a850a87296918497a387a39183a943924384a1a3814381a0818031
private theorem box17503_15_gram2328_checked : box17503_15_gram2328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2326_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2328_run (by decide +kernel)

def box17503_15_gram2326 : Tree 11 := .split 16 0x42513240213093a8325454a192a14381a2514251a94151a884a140a1a381a081 1 8 (183193870188513) box17503_15_gram2327 box17503_15_gram2328
private theorem box17503_15_gram2326_checked : box17503_15_gram2326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2325_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2326_run box17503_15_gram2326_left_eq box17503_15_gram2326_right_eq box17503_15_gram2327_checked box17503_15_gram2328_checked

private def box17503_15_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2325_right.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198918487a184a140a1a381a081a9416120))).map Grid.toRows)
private def box17503_15_gram2329_run0 : Option (Grid 11) := box17503_15_gram2329_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run0_eq : (box17503_15_gram2325_right.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198918487a184a140a1a381a081a9416120)) = box17503_15_gram2329_run0 := by decide +kernel

private def box17503_15_gram2329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run0.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198))).map Grid.toRows)
private def box17503_15_gram2329_run8 : Option (Grid 11) := box17503_15_gram2329_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run8_eq : (box17503_15_gram2329_run0.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198)) = box17503_15_gram2329_run8 := by decide +kernel

private def box17503_15_gram2329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run8.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a941))).map Grid.toRows)
private def box17503_15_gram2329_run16 : Option (Grid 11) := box17503_15_gram2329_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run16_eq : (box17503_15_gram2329_run8.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a941)) = box17503_15_gram2329_run16 := by decide +kernel

private def box17503_15_gram2329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run16.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a94164502130))).map Grid.toRows)
private def box17503_15_gram2329_run24 : Option (Grid 11) := box17503_15_gram2329_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run24_eq : (box17503_15_gram2329_run16.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a94164502130)) = box17503_15_gram2329_run24 := by decide +kernel

private def box17503_15_gram2329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run24.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a8))).map Grid.toRows)
private def box17503_15_gram2329_run32 : Option (Grid 11) := box17503_15_gram2329_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run32_eq : (box17503_15_gram2329_run24.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a8)) = box17503_15_gram2329_run32 := by decide +kernel

private def box17503_15_gram2329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run32.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a980324021309062))).map Grid.toRows)
private def box17503_15_gram2329_run40 : Option (Grid 11) := box17503_15_gram2329_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run40_eq : (box17503_15_gram2329_run32.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a980324021309062)) = box17503_15_gram2329_run40 := by decide +kernel

private def box17503_15_gram2329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run40.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130))).map Grid.toRows)
private def box17503_15_gram2329_run48 : Option (Grid 11) := box17503_15_gram2329_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run48_eq : (box17503_15_gram2329_run40.bind (run row17503Orientation.signs 8 0x90626051923165213290612090a8619560542193906265719251a9412130)) = box17503_15_gram2329_run48 := by decide +kernel

private def box17503_15_gram2329_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2329_run48.bind (run row17503Orientation.signs 7 0x90626051923165213290612090a8))).map Grid.toRows)
private def box17503_15_gram2329_run56 : Option (Grid 11) := box17503_15_gram2329_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2329_run56_eq : (box17503_15_gram2329_run48.bind (run row17503Orientation.signs 7 0x90626051923165213290612090a8)) = box17503_15_gram2329_run56 := by decide +kernel

private theorem box17503_15_gram2329_run : box17503_15_gram2325_right.bind (run row17503Orientation.signs 63 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198918487a184a140a1a381a081a9416120) = box17503_15_gram2329_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198918487a184a140a1a381a081a9416120 box17503_15_gram2329_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198 box17503_15_gram2329_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a941 box17503_15_gram2329_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a94164502130 box17503_15_gram2329_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a8 box17503_15_gram2329_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a980324021309062 box17503_15_gram2329_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x90626051923165213290612090a8619560542193906265719251a9412130 box17503_15_gram2329_run48_eq (box17503_15_gram2329_run56_eq)))))))

def box17503_15_gram2329 : Tree 11 := .close 63 0x90626051923165213290612090a8619560542193906265719251a9412130612095a893a891a4a98032402130906292514251a941954192313240213091a861943254605491834251a9416450213093a891a83254918354a165714251a94195a875a893a853a851a850a843986198918487a184a140a1a381a081a9416120
private theorem box17503_15_gram2329_checked : box17503_15_gram2329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2325_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2329_run (by decide +kernel)

def box17503_15_gram2325 : Tree 11 := .split 17 0x918393a8a941213032549183425193a854a14381a94153a851a89184918384a1a381 8 10 (-23055288560168) box17503_15_gram2326 box17503_15_gram2329
private theorem box17503_15_gram2325_checked : box17503_15_gram2325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2324_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2325_run box17503_15_gram2325_left_eq box17503_15_gram2325_right_eq box17503_15_gram2326_checked box17503_15_gram2329_checked

private def box17503_15_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2324_right.bind (run row17503Orientation.signs 8 0x9183213093a832544251a941918393a854a14381a94153a851a851a49184918384a1a381))).map Grid.toRows)
private def box17503_15_gram2330_run0 : Option (Grid 11) := box17503_15_gram2330_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2330_run0_eq : (box17503_15_gram2324_right.bind (run row17503Orientation.signs 8 0x9183213093a832544251a941918393a854a14381a94153a851a851a49184918384a1a381)) = box17503_15_gram2330_run0 := by decide +kernel

private def box17503_15_gram2330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2330_run0.bind (run row17503Orientation.signs 8 0x9183213093a832544251a941918393a854a14381))).map Grid.toRows)
private def box17503_15_gram2330_run8 : Option (Grid 11) := box17503_15_gram2330_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2330_run8_eq : (box17503_15_gram2330_run0.bind (run row17503Orientation.signs 8 0x9183213093a832544251a941918393a854a14381)) = box17503_15_gram2330_run8 := by decide +kernel

private def box17503_15_gram2330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2330_run8.bind (run row17503Orientation.signs 2 0x91832130))).map Grid.toRows)
private def box17503_15_gram2330_run16 : Option (Grid 11) := box17503_15_gram2330_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2330_run16_eq : (box17503_15_gram2330_run8.bind (run row17503Orientation.signs 2 0x91832130)) = box17503_15_gram2330_run16 := by decide +kernel

private theorem box17503_15_gram2330_run : box17503_15_gram2324_right.bind (run row17503Orientation.signs 18 0x9183213093a832544251a941918393a854a14381a94153a851a851a49184918384a1a381) = box17503_15_gram2330_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9183213093a832544251a941918393a854a14381a94153a851a851a49184918384a1a381 box17503_15_gram2330_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9183213093a832544251a941918393a854a14381 box17503_15_gram2330_run8_eq (box17503_15_gram2330_run16_eq))

private def box17503_15_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2330_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2330_left : Option (Grid 11) := box17503_15_gram2330_leftRows.map Grid.ofRows
private theorem box17503_15_gram2330_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2330_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2330_left := by decide +kernel

private def box17503_15_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2330_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2330_right : Option (Grid 11) := box17503_15_gram2330_rightRows.map Grid.ofRows
private theorem box17503_15_gram2330_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2330_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2330_right := by decide +kernel

private def box17503_15_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2330_left.bind (run row17503Orientation.signs 6 0x95a893a853a884a1a381a941))).map Grid.toRows)
private def box17503_15_gram2331_run0 : Option (Grid 11) := box17503_15_gram2331_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2331_run0_eq : (box17503_15_gram2330_left.bind (run row17503Orientation.signs 6 0x95a893a853a884a1a381a941)) = box17503_15_gram2331_run0 := by decide +kernel

private theorem box17503_15_gram2331_run : box17503_15_gram2330_left.bind (run row17503Orientation.signs 6 0x95a893a853a884a1a381a941) = box17503_15_gram2331_run0 :=
  box17503_15_gram2331_run0_eq

private def box17503_15_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2331_run0 0 0 1 8 (183193870188513) false).map Grid.toRows)
private def box17503_15_gram2331_left : Option (Grid 11) := box17503_15_gram2331_leftRows.map Grid.ofRows
private theorem box17503_15_gram2331_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2331_run0 0 0 1 8 (183193870188513) false = box17503_15_gram2331_left := by decide +kernel

private def box17503_15_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2331_run0 0 0 1 8 (183193870188513) true).map Grid.toRows)
private def box17503_15_gram2331_right : Option (Grid 11) := box17503_15_gram2331_rightRows.map Grid.ofRows
private theorem box17503_15_gram2331_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2331_run0 0 0 1 8 (183193870188513) true = box17503_15_gram2331_right := by decide +kernel

private def box17503_15_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2331_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2332_run0 : Option (Grid 11) := box17503_15_gram2332_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2332_run0_eq : (box17503_15_gram2331_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031)) = box17503_15_gram2332_run0 := by decide +kernel

private def box17503_15_gram2332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2332_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184))).map Grid.toRows)
private def box17503_15_gram2332_run8 : Option (Grid 11) := box17503_15_gram2332_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2332_run8_eq : (box17503_15_gram2332_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a89184)) = box17503_15_gram2332_run8 := by decide +kernel

private def box17503_15_gram2332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2332_run8.bind (run row17503Orientation.signs 4 0x80944093905292a1))).map Grid.toRows)
private def box17503_15_gram2332_run16 : Option (Grid 11) := box17503_15_gram2332_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2332_run16_eq : (box17503_15_gram2332_run8.bind (run row17503Orientation.signs 4 0x80944093905292a1)) = box17503_15_gram2332_run16 := by decide +kernel

private theorem box17503_15_gram2332_run : box17503_15_gram2331_left.bind (run row17503Orientation.signs 20 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031) = box17503_15_gram2332_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031 box17503_15_gram2332_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80944093905292a14381a251215093a851a890a850a89184 box17503_15_gram2332_run8_eq (box17503_15_gram2332_run16_eq))

def box17503_15_gram2332 : Tree 11 := .close 20 0x80944093905292a14381a251215093a851a890a850a89184a943954384a140a1a3814381a0818031
private theorem box17503_15_gram2332_checked : box17503_15_gram2332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2331_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2332_run (by decide +kernel)

private def box17503_15_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2331_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a891849183a943954384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2333_run0 : Option (Grid 11) := box17503_15_gram2333_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2333_run0_eq : (box17503_15_gram2331_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a891849183a943954384a140a1a3814381a0818031)) = box17503_15_gram2333_run0 := by decide +kernel

private def box17503_15_gram2333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2333_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a891849183))).map Grid.toRows)
private def box17503_15_gram2333_run8 : Option (Grid 11) := box17503_15_gram2333_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2333_run8_eq : (box17503_15_gram2333_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215093a851a890a850a891849183)) = box17503_15_gram2333_run8 := by decide +kernel

private def box17503_15_gram2333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2333_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381))).map Grid.toRows)
private def box17503_15_gram2333_run16 : Option (Grid 11) := box17503_15_gram2333_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2333_run16_eq : (box17503_15_gram2333_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381)) = box17503_15_gram2333_run16 := by decide +kernel

private theorem box17503_15_gram2333_run : box17503_15_gram2331_right.bind (run row17503Orientation.signs 21 0x80944093905292a14381a251215093a851a890a850a891849183a943954384a140a1a3814381a0818031) = box17503_15_gram2333_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80944093905292a14381a251215093a851a890a850a891849183a943954384a140a1a3814381a0818031 box17503_15_gram2333_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905292a14381a251215093a851a890a850a891849183 box17503_15_gram2333_run8_eq (box17503_15_gram2333_run16_eq))

def box17503_15_gram2333 : Tree 11 := .close 21 0x80944093905292a14381a251215093a851a890a850a891849183a943954384a140a1a3814381a0818031
private theorem box17503_15_gram2333_checked : box17503_15_gram2333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2331_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2333_run (by decide +kernel)

def box17503_15_gram2331 : Tree 11 := .split 6 0x95a893a853a884a1a381a941 1 8 (183193870188513) box17503_15_gram2332 box17503_15_gram2333
private theorem box17503_15_gram2331_checked : box17503_15_gram2331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2330_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2331_run box17503_15_gram2331_left_eq box17503_15_gram2331_right_eq box17503_15_gram2332_checked box17503_15_gram2333_checked

private def box17503_15_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2330_right.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120))).map Grid.toRows)
private def box17503_15_gram2334_run0 : Option (Grid 11) := box17503_15_gram2334_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run0_eq : (box17503_15_gram2330_right.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120)) = box17503_15_gram2334_run0 := by decide +kernel

private def box17503_15_gram2334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run0.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398))).map Grid.toRows)
private def box17503_15_gram2334_run8 : Option (Grid 11) := box17503_15_gram2334_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run8_eq : (box17503_15_gram2334_run0.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398)) = box17503_15_gram2334_run8 := by decide +kernel

private def box17503_15_gram2334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run8.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251))).map Grid.toRows)
private def box17503_15_gram2334_run16 : Option (Grid 11) := box17503_15_gram2334_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run16_eq : (box17503_15_gram2334_run8.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251)) = box17503_15_gram2334_run16 := by decide +kernel

private def box17503_15_gram2334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run16.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240))).map Grid.toRows)
private def box17503_15_gram2334_run24 : Option (Grid 11) := box17503_15_gram2334_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run24_eq : (box17503_15_gram2334_run16.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240)) = box17503_15_gram2334_run24 := by decide +kernel

private def box17503_15_gram2334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run24.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a8))).map Grid.toRows)
private def box17503_15_gram2334_run32 : Option (Grid 11) := box17503_15_gram2334_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run32_eq : (box17503_15_gram2334_run24.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a8)) = box17503_15_gram2334_run32 := by decide +kernel

private def box17503_15_gram2334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run32.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a8605491839062))).map Grid.toRows)
private def box17503_15_gram2334_run40 : Option (Grid 11) := box17503_15_gram2334_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run40_eq : (box17503_15_gram2334_run32.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a8605491839062)) = box17503_15_gram2334_run40 := by decide +kernel

private def box17503_15_gram2334_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run40.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a46054906265719251))).map Grid.toRows)
private def box17503_15_gram2334_run48 : Option (Grid 11) := box17503_15_gram2334_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run48_eq : (box17503_15_gram2334_run40.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a46054906265719251)) = box17503_15_gram2334_run48 := by decide +kernel

private def box17503_15_gram2334_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run48.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980))).map Grid.toRows)
private def box17503_15_gram2334_run56 : Option (Grid 11) := box17503_15_gram2334_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run56_eq : (box17503_15_gram2334_run48.bind (run row17503Orientation.signs 8 0xa091a941a041a980913093a890a8409891a490629251a9419541a980)) = box17503_15_gram2334_run56 := by decide +kernel

private def box17503_15_gram2334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2334_run56.bind (run row17503Orientation.signs 6 0xa091a941a041a980913093a8))).map Grid.toRows)
private def box17503_15_gram2334_run64 : Option (Grid 11) := box17503_15_gram2334_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2334_run64_eq : (box17503_15_gram2334_run56.bind (run row17503Orientation.signs 6 0xa091a941a041a980913093a8)) = box17503_15_gram2334_run64 := by decide +kernel

private theorem box17503_15_gram2334_run : box17503_15_gram2330_right.bind (run row17503Orientation.signs 70 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120) = box17503_15_gram2334_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120 box17503_15_gram2334_run0_eq (run_from_eq row17503Orientation.signs 8 54 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398 box17503_15_gram2334_run8_eq (run_from_eq row17503Orientation.signs 8 46 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251 box17503_15_gram2334_run16_eq (run_from_eq row17503Orientation.signs 8 38 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240 box17503_15_gram2334_run24_eq (run_from_eq row17503Orientation.signs 8 30 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a8 box17503_15_gram2334_run32_eq (run_from_eq row17503Orientation.signs 8 22 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a8605491839062 box17503_15_gram2334_run40_eq (run_from_eq row17503Orientation.signs 8 14 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a46054906265719251 box17503_15_gram2334_run48_eq (run_from_eq row17503Orientation.signs 8 6 0xa091a941a041a980913093a890a8409891a490629251a9419541a980 box17503_15_gram2334_run56_eq (box17503_15_gram2334_run64_eq))))))))

def box17503_15_gram2334 : Tree 11 := .close 70 0xa091a941a041a980913093a890a8409891a490629251a9419541a980918095a890a891a460549062657192519541a9802130612091a860549183906265719251a941954132402130612093a891a89183924392a1a2514251a9413240213093a832546054918354a165714251a94195a875a893a853a851a850a84398918487a384a140a1a381a081a9416120
private theorem box17503_15_gram2334_checked : box17503_15_gram2334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2330_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2334_run (by decide +kernel)

def box17503_15_gram2330 : Tree 11 := .split 18 0x9183213093a832544251a941918393a854a14381a94153a851a851a49184918384a1a381 8 10 (-23055288560168) box17503_15_gram2331 box17503_15_gram2334
private theorem box17503_15_gram2330_checked : box17503_15_gram2330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2324_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2330_run box17503_15_gram2330_left_eq box17503_15_gram2330_right_eq box17503_15_gram2331_checked box17503_15_gram2334_checked

def box17503_15_gram2324 : Tree 11 := .split 5 0x938187a39183a3818031 1 10 (133563052548788) box17503_15_gram2325 box17503_15_gram2330
private theorem box17503_15_gram2324_checked : box17503_15_gram2324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2323_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2324_run box17503_15_gram2324_left_eq box17503_15_gram2324_right_eq box17503_15_gram2325_checked box17503_15_gram2330_checked

private def box17503_15_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2323_right.bind (run row17503Orientation.signs 3 0x938191838031))).map Grid.toRows)
private def box17503_15_gram2335_run0 : Option (Grid 11) := box17503_15_gram2335_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2335_run0_eq : (box17503_15_gram2323_right.bind (run row17503Orientation.signs 3 0x938191838031)) = box17503_15_gram2335_run0 := by decide +kernel

private theorem box17503_15_gram2335_run : box17503_15_gram2323_right.bind (run row17503Orientation.signs 3 0x938191838031) = box17503_15_gram2335_run0 :=
  box17503_15_gram2335_run0_eq

private def box17503_15_gram2335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2335_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2335_left : Option (Grid 11) := box17503_15_gram2335_leftRows.map Grid.ofRows
private theorem box17503_15_gram2335_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2335_run0 0 0 1 10 (133563052548788) false = box17503_15_gram2335_left := by decide +kernel

private def box17503_15_gram2335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2335_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2335_right : Option (Grid 11) := box17503_15_gram2335_rightRows.map Grid.ofRows
private theorem box17503_15_gram2335_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2335_run0 0 0 1 10 (133563052548788) true = box17503_15_gram2335_right := by decide +kernel

private def box17503_15_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2335_left.bind (run row17503Orientation.signs 8 0x91a8a9413254918393a84251a941918393a854a14381a94153a891a851a8918484a1a381))).map Grid.toRows)
private def box17503_15_gram2336_run0 : Option (Grid 11) := box17503_15_gram2336_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2336_run0_eq : (box17503_15_gram2335_left.bind (run row17503Orientation.signs 8 0x91a8a9413254918393a84251a941918393a854a14381a94153a891a851a8918484a1a381)) = box17503_15_gram2336_run0 := by decide +kernel

private def box17503_15_gram2336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2336_run0.bind (run row17503Orientation.signs 8 0x91a8a9413254918393a84251a941918393a854a1))).map Grid.toRows)
private def box17503_15_gram2336_run8 : Option (Grid 11) := box17503_15_gram2336_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2336_run8_eq : (box17503_15_gram2336_run0.bind (run row17503Orientation.signs 8 0x91a8a9413254918393a84251a941918393a854a1)) = box17503_15_gram2336_run8 := by decide +kernel

private def box17503_15_gram2336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2336_run8.bind (run row17503Orientation.signs 2 0x91a8a941))).map Grid.toRows)
private def box17503_15_gram2336_run16 : Option (Grid 11) := box17503_15_gram2336_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2336_run16_eq : (box17503_15_gram2336_run8.bind (run row17503Orientation.signs 2 0x91a8a941)) = box17503_15_gram2336_run16 := by decide +kernel

private theorem box17503_15_gram2336_run : box17503_15_gram2335_left.bind (run row17503Orientation.signs 18 0x91a8a9413254918393a84251a941918393a854a14381a94153a891a851a8918484a1a381) = box17503_15_gram2336_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a8a9413254918393a84251a941918393a854a14381a94153a891a851a8918484a1a381 box17503_15_gram2336_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a8a9413254918393a84251a941918393a854a1 box17503_15_gram2336_run8_eq (box17503_15_gram2336_run16_eq))

private def box17503_15_gram2336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2336_run16 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2336_left : Option (Grid 11) := box17503_15_gram2336_leftRows.map Grid.ofRows
private theorem box17503_15_gram2336_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2336_run16 0 0 8 10 (-23055288560168) false = box17503_15_gram2336_left := by decide +kernel

private def box17503_15_gram2336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2336_run16 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2336_right : Option (Grid 11) := box17503_15_gram2336_rightRows.map Grid.ofRows
private theorem box17503_15_gram2336_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2336_run16 0 0 8 10 (-23055288560168) true = box17503_15_gram2336_right := by decide +kernel

private def box17503_15_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2336_left.bind (run row17503Orientation.signs 8 0x54a195a893a853a851a884a1a381a941))).map Grid.toRows)
private def box17503_15_gram2337_run0 : Option (Grid 11) := box17503_15_gram2337_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2337_run0_eq : (box17503_15_gram2336_left.bind (run row17503Orientation.signs 8 0x54a195a893a853a851a884a1a381a941)) = box17503_15_gram2337_run0 := by decide +kernel

private theorem box17503_15_gram2337_run : box17503_15_gram2336_left.bind (run row17503Orientation.signs 8 0x54a195a893a853a851a884a1a381a941) = box17503_15_gram2337_run0 :=
  box17503_15_gram2337_run0_eq

private def box17503_15_gram2337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2337_run0 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram2337_left : Option (Grid 11) := box17503_15_gram2337_leftRows.map Grid.ofRows
private theorem box17503_15_gram2337_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2337_run0 0 0 1 8 (195128340053689) false = box17503_15_gram2337_left := by decide +kernel

private def box17503_15_gram2337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2337_run0 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram2337_right : Option (Grid 11) := box17503_15_gram2337_rightRows.map Grid.ofRows
private theorem box17503_15_gram2337_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2337_run0 0 0 1 8 (195128340053689) true = box17503_15_gram2337_right := by decide +kernel

private def box17503_15_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2337_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251a9419541215051a850a89184918384a140a1a0818031))).map Grid.toRows)
private def box17503_15_gram2338_run0 : Option (Grid 11) := box17503_15_gram2338_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2338_run0_eq : (box17503_15_gram2337_left.bind (run row17503Orientation.signs 8 0x4098905292a1a251a9419541215051a850a89184918384a140a1a0818031)) = box17503_15_gram2338_run0 := by decide +kernel

private def box17503_15_gram2338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2338_run0.bind (run row17503Orientation.signs 7 0x4098905292a1a251a94195412150))).map Grid.toRows)
private def box17503_15_gram2338_run8 : Option (Grid 11) := box17503_15_gram2338_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2338_run8_eq : (box17503_15_gram2338_run0.bind (run row17503Orientation.signs 7 0x4098905292a1a251a94195412150)) = box17503_15_gram2338_run8 := by decide +kernel

private theorem box17503_15_gram2338_run : box17503_15_gram2337_left.bind (run row17503Orientation.signs 15 0x4098905292a1a251a9419541215051a850a89184918384a140a1a0818031) = box17503_15_gram2338_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098905292a1a251a9419541215051a850a89184918384a140a1a0818031 box17503_15_gram2338_run0_eq (box17503_15_gram2338_run8_eq)

def box17503_15_gram2338 : Tree 11 := .close 15 0x4098905292a1a251a9419541215051a850a89184918384a140a1a0818031
private theorem box17503_15_gram2338_checked : box17503_15_gram2338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2337_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2338_run (by decide +kernel)

private def box17503_15_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2337_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a851a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2339_run0 : Option (Grid 11) := box17503_15_gram2339_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2339_run0_eq : (box17503_15_gram2337_right.bind (run row17503Orientation.signs 8 0x905292a1a251215095a851a890a850a8a9439543a3814381a0818031)) = box17503_15_gram2339_run0 := by decide +kernel

private def box17503_15_gram2339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2339_run0.bind (run row17503Orientation.signs 6 0x905292a1a251215095a851a8))).map Grid.toRows)
private def box17503_15_gram2339_run8 : Option (Grid 11) := box17503_15_gram2339_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2339_run8_eq : (box17503_15_gram2339_run0.bind (run row17503Orientation.signs 6 0x905292a1a251215095a851a8)) = box17503_15_gram2339_run8 := by decide +kernel

private theorem box17503_15_gram2339_run : box17503_15_gram2337_right.bind (run row17503Orientation.signs 14 0x905292a1a251215095a851a890a850a8a9439543a3814381a0818031) = box17503_15_gram2339_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a251215095a851a890a850a8a9439543a3814381a0818031 box17503_15_gram2339_run0_eq (box17503_15_gram2339_run8_eq)

def box17503_15_gram2339 : Tree 11 := .close 14 0x905292a1a251215095a851a890a850a8a9439543a3814381a0818031
private theorem box17503_15_gram2339_checked : box17503_15_gram2339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2337_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2339_run (by decide +kernel)

def box17503_15_gram2337 : Tree 11 := .split 8 0x54a195a893a853a851a884a1a381a941 1 8 (195128340053689) box17503_15_gram2338 box17503_15_gram2339
private theorem box17503_15_gram2337_checked : box17503_15_gram2337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2336_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2337_run box17503_15_gram2337_left_eq box17503_15_gram2337_right_eq box17503_15_gram2338_checked box17503_15_gram2339_checked

private def box17503_15_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2336_right.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a84398619487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2340_run0 : Option (Grid 11) := box17503_15_gram2340_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run0_eq : (box17503_15_gram2336_right.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a84398619487a384a140a1a381a081a941)) = box17503_15_gram2340_run0 := by decide +kernel

private def box17503_15_gram2340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run0.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram2340_run8 : Option (Grid 11) := box17503_15_gram2340_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run8_eq : (box17503_15_gram2340_run0.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a8)) = box17503_15_gram2340_run8 := by decide +kernel

private def box17503_15_gram2340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run8.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a941))).map Grid.toRows)
private def box17503_15_gram2340_run16 : Option (Grid 11) := box17503_15_gram2340_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run16_eq : (box17503_15_gram2340_run8.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a941)) = box17503_15_gram2340_run16 := by decide +kernel

private def box17503_15_gram2340_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run16.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a9419541645032402130))).map Grid.toRows)
private def box17503_15_gram2340_run24 : Option (Grid 11) := box17503_15_gram2340_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run24_eq : (box17503_15_gram2340_run16.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a9419541645032402130)) = box17503_15_gram2340_run24 := by decide +kernel

private def box17503_15_gram2340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run24.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8))).map Grid.toRows)
private def box17503_15_gram2340_run32 : Option (Grid 11) := box17503_15_gram2340_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run32_eq : (box17503_15_gram2340_run24.bind (run row17503Orientation.signs 8 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8)) = box17503_15_gram2340_run32 := by decide +kernel

private def box17503_15_gram2340_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run32.bind (run row17503Orientation.signs 8 0x906292a1a251605121306120321061952154))).map Grid.toRows)
private def box17503_15_gram2340_run40 : Option (Grid 11) := box17503_15_gram2340_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run40_eq : (box17503_15_gram2340_run32.bind (run row17503Orientation.signs 8 0x906292a1a251605121306120321061952154)) = box17503_15_gram2340_run40 := by decide +kernel

private def box17503_15_gram2340_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2340_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_15_gram2340_run48 : Option (Grid 11) := box17503_15_gram2340_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2340_run48_eq : (box17503_15_gram2340_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_15_gram2340_run48 := by decide +kernel

private theorem box17503_15_gram2340_run : box17503_15_gram2336_right.bind (run row17503Orientation.signs 49 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a84398619487a384a140a1a381a081a941) = box17503_15_gram2340_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a84398619487a384a140a1a381a081a941 box17503_15_gram2340_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a8 box17503_15_gram2340_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a941 box17503_15_gram2340_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a9419541645032402130 box17503_15_gram2340_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8 box17503_15_gram2340_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x906292a1a251605121306120321061952154 box17503_15_gram2340_run40_eq (box17503_15_gram2340_run48_eq))))))

def box17503_15_gram2340 : Tree 11 := .close 49 0x906292a1a2516051213061203210619521544293925195413290213093a891a890a8619490629251a941954164503240213091a860549183924354a165714251a9412150324095a875a893a891a851a850a84398619487a384a140a1a381a081a941
private theorem box17503_15_gram2340_checked : box17503_15_gram2340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2336_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2340_run (by decide +kernel)

def box17503_15_gram2336 : Tree 11 := .split 18 0x91a8a9413254918393a84251a941918393a854a14381a94153a891a851a8918484a1a381 8 10 (-23055288560168) box17503_15_gram2337 box17503_15_gram2340
private theorem box17503_15_gram2336_checked : box17503_15_gram2336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2335_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2336_run box17503_15_gram2336_left_eq box17503_15_gram2336_right_eq box17503_15_gram2337_checked box17503_15_gram2340_checked

private def box17503_15_gram2341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2335_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191a854a151a851a4918484a1a381))).map Grid.toRows)
private def box17503_15_gram2341_run0 : Option (Grid 11) := box17503_15_gram2341_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2341_run0_eq : (box17503_15_gram2335_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191a854a151a851a4918484a1a381)) = box17503_15_gram2341_run0 := by decide +kernel

private def box17503_15_gram2341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2341_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_15_gram2341_run8 : Option (Grid 11) := box17503_15_gram2341_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2341_run8_eq : (box17503_15_gram2341_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8)) = box17503_15_gram2341_run8 := by decide +kernel

private def box17503_15_gram2341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2341_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a941))).map Grid.toRows)
private def box17503_15_gram2341_run16 : Option (Grid 11) := box17503_15_gram2341_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2341_run16_eq : (box17503_15_gram2341_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a941)) = box17503_15_gram2341_run16 := by decide +kernel

private def box17503_15_gram2341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2341_run16.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_15_gram2341_run24 : Option (Grid 11) := box17503_15_gram2341_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2341_run24_eq : (box17503_15_gram2341_run16.bind (run row17503Orientation.signs 6 0x93a891a89183a94193a891a8)) = box17503_15_gram2341_run24 := by decide +kernel

private theorem box17503_15_gram2341_run : box17503_15_gram2335_right.bind (run row17503Orientation.signs 30 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191a854a151a851a4918484a1a381) = box17503_15_gram2341_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191a854a151a851a4918484a1a381 box17503_15_gram2341_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8 box17503_15_gram2341_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a941 box17503_15_gram2341_run16_eq (box17503_15_gram2341_run24_eq)))

private def box17503_15_gram2341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2341_run24 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2341_left : Option (Grid 11) := box17503_15_gram2341_leftRows.map Grid.ofRows
private theorem box17503_15_gram2341_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2341_run24 0 0 8 10 (-23055288560168) false = box17503_15_gram2341_left := by decide +kernel

private def box17503_15_gram2341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2341_run24 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2341_right : Option (Grid 11) := box17503_15_gram2341_rightRows.map Grid.ofRows
private theorem box17503_15_gram2341_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2341_run24 0 0 8 10 (-23055288560168) true = box17503_15_gram2341_right := by decide +kernel

private def box17503_15_gram2342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2341_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a850a89285918384a140a1a081a9419541))).map Grid.toRows)
private def box17503_15_gram2342_run0 : Option (Grid 11) := box17503_15_gram2342_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2342_run0_eq : (box17503_15_gram2341_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a850a89285918384a140a1a081a9419541)) = box17503_15_gram2342_run0 := by decide +kernel

private def box17503_15_gram2342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2342_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a8))).map Grid.toRows)
private def box17503_15_gram2342_run8 : Option (Grid 11) := box17503_15_gram2342_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2342_run8_eq : (box17503_15_gram2342_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a8)) = box17503_15_gram2342_run8 := by decide +kernel

private def box17503_15_gram2342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2342_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a0985098))).map Grid.toRows)
private def box17503_15_gram2342_run16 : Option (Grid 11) := box17503_15_gram2342_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2342_run16_eq : (box17503_15_gram2342_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a0985098)) = box17503_15_gram2342_run16 := by decide +kernel

private def box17503_15_gram2342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2342_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a980))).map Grid.toRows)
private def box17503_15_gram2342_run24 : Option (Grid 11) := box17503_15_gram2342_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2342_run24_eq : (box17503_15_gram2342_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a980)) = box17503_15_gram2342_run24 := by decide +kernel

private def box17503_15_gram2342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2342_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram2342_run32 : Option (Grid 11) := box17503_15_gram2342_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2342_run32_eq : (box17503_15_gram2342_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram2342_run32 := by decide +kernel

private theorem box17503_15_gram2342_run : box17503_15_gram2341_left.bind (run row17503Orientation.signs 33 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a850a89285918384a140a1a081a9419541) = box17503_15_gram2342_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a850a89285918384a140a1a081a9419541 box17503_15_gram2342_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a8 box17503_15_gram2342_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a0985098 box17503_15_gram2342_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a190a150a1a251a9419541a041a980 box17503_15_gram2342_run24_eq (box17503_15_gram2342_run32_eq))))

def box17503_15_gram2342 : Tree 11 := .close 33 0x905292a190a150a1a251a9419541a041a98021509140913093a891a850a8a09850984098905254a1a94195a891a851a890a850a89285918384a140a1a081a9419541
private theorem box17503_15_gram2342_checked : box17503_15_gram2342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2341_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2342_run (by decide +kernel)

private def box17503_15_gram2343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2341_right.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a843986194918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2343_run0 : Option (Grid 11) := box17503_15_gram2343_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2343_run0_eq : (box17503_15_gram2341_right.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a843986194918487a384a140a1a381a081)) = box17503_15_gram2343_run0 := by decide +kernel

private def box17503_15_gram2343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2343_run0.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a8))).map Grid.toRows)
private def box17503_15_gram2343_run8 : Option (Grid 11) := box17503_15_gram2343_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2343_run8_eq : (box17503_15_gram2343_run0.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a8)) = box17503_15_gram2343_run8 := by decide +kernel

private def box17503_15_gram2343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2343_run8.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941))).map Grid.toRows)
private def box17503_15_gram2343_run16 : Option (Grid 11) := box17503_15_gram2343_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2343_run16_eq : (box17503_15_gram2343_run8.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941)) = box17503_15_gram2343_run16 := by decide +kernel

private def box17503_15_gram2343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2343_run16.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8))).map Grid.toRows)
private def box17503_15_gram2343_run24 : Option (Grid 11) := box17503_15_gram2343_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2343_run24_eq : (box17503_15_gram2343_run16.bind (run row17503Orientation.signs 8 0x905295415041918090a8409890629251a941213095a891a8)) = box17503_15_gram2343_run24 := by decide +kernel

private def box17503_15_gram2343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2343_run24.bind (run row17503Orientation.signs 4 0x9052954150419180))).map Grid.toRows)
private def box17503_15_gram2343_run32 : Option (Grid 11) := box17503_15_gram2343_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2343_run32_eq : (box17503_15_gram2343_run24.bind (run row17503Orientation.signs 4 0x9052954150419180)) = box17503_15_gram2343_run32 := by decide +kernel

private theorem box17503_15_gram2343_run : box17503_15_gram2341_right.bind (run row17503Orientation.signs 36 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a843986194918487a384a140a1a381a081) = box17503_15_gram2343_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a843986194918487a384a140a1a381a081 box17503_15_gram2343_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a8 box17503_15_gram2343_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941 box17503_15_gram2343_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x905295415041918090a8409890629251a941213095a891a8 box17503_15_gram2343_run24_eq (box17503_15_gram2343_run32_eq))))

def box17503_15_gram2343 : Tree 11 := .close 36 0x905295415041918090a8409890629251a941213095a891a8928532546054918354a165714251a941954175a893a853a891a851a890a850a843986194918487a384a140a1a381a081
private theorem box17503_15_gram2343_checked : box17503_15_gram2343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2341_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2343_run (by decide +kernel)

def box17503_15_gram2341 : Tree 11 := .split 30 0x93a891a89183a94193a891a882a59183a251a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191a854a151a851a4918484a1a381 8 10 (-23055288560168) box17503_15_gram2342 box17503_15_gram2343
private theorem box17503_15_gram2341_checked : box17503_15_gram2341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2335_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2341_run box17503_15_gram2341_left_eq box17503_15_gram2341_right_eq box17503_15_gram2342_checked box17503_15_gram2343_checked

def box17503_15_gram2335 : Tree 11 := .split 3 0x938191838031 1 10 (133563052548788) box17503_15_gram2336 box17503_15_gram2341
private theorem box17503_15_gram2335_checked : box17503_15_gram2335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2323_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2335_run box17503_15_gram2335_left_eq box17503_15_gram2335_right_eq box17503_15_gram2336_checked box17503_15_gram2341_checked

def box17503_15_gram2323 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram2324 box17503_15_gram2335
private theorem box17503_15_gram2323_checked : box17503_15_gram2323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2322_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2323_run box17503_15_gram2323_left_eq box17503_15_gram2323_right_eq box17503_15_gram2324_checked box17503_15_gram2335_checked

private def box17503_15_gram2344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2322_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938175a887a5918375a154a195a851a8918484a1))).map Grid.toRows)
private def box17503_15_gram2344_run0 : Option (Grid 11) := box17503_15_gram2344_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2344_run0_eq : (box17503_15_gram2322_right.bind (run row17503Orientation.signs 8 0x91839381918393819183938175a887a5918375a154a195a851a8918484a1)) = box17503_15_gram2344_run0 := by decide +kernel

private def box17503_15_gram2344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2344_run0.bind (run row17503Orientation.signs 7 0x91839381918393819183938175a8))).map Grid.toRows)
private def box17503_15_gram2344_run8 : Option (Grid 11) := box17503_15_gram2344_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2344_run8_eq : (box17503_15_gram2344_run0.bind (run row17503Orientation.signs 7 0x91839381918393819183938175a8)) = box17503_15_gram2344_run8 := by decide +kernel

private theorem box17503_15_gram2344_run : box17503_15_gram2322_right.bind (run row17503Orientation.signs 15 0x91839381918393819183938175a887a5918375a154a195a851a8918484a1) = box17503_15_gram2344_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91839381918393819183938175a887a5918375a154a195a851a8918484a1 box17503_15_gram2344_run0_eq (box17503_15_gram2344_run8_eq)

private def box17503_15_gram2344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2344_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2344_left : Option (Grid 11) := box17503_15_gram2344_leftRows.map Grid.ofRows
private theorem box17503_15_gram2344_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2344_run8 0 0 1 8 (189161105121101) false = box17503_15_gram2344_left := by decide +kernel

private def box17503_15_gram2344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2344_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2344_right : Option (Grid 11) := box17503_15_gram2344_rightRows.map Grid.ofRows
private theorem box17503_15_gram2344_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2344_run8 0 0 1 8 (189161105121101) true = box17503_15_gram2344_right := by decide +kernel

private def box17503_15_gram2345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2344_left.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a3918384a1a38193814381a0814251a9418031))).map Grid.toRows)
private def box17503_15_gram2345_run0 : Option (Grid 11) := box17503_15_gram2345_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run0_eq : (box17503_15_gram2344_left.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a3918384a1a38193814381a0814251a9418031)) = box17503_15_gram2345_run0 := by decide +kernel

private def box17503_15_gram2345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run0.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a39183))).map Grid.toRows)
private def box17503_15_gram2345_run8 : Option (Grid 11) := box17503_15_gram2345_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run8_eq : (box17503_15_gram2345_run0.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a39183)) = box17503_15_gram2345_run8 := by decide +kernel

private def box17503_15_gram2345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run8.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a941))).map Grid.toRows)
private def box17503_15_gram2345_run16 : Option (Grid 11) := box17503_15_gram2345_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run16_eq : (box17503_15_gram2345_run8.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a941)) = box17503_15_gram2345_run16 := by decide +kernel

private def box17503_15_gram2345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run16.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183))).map Grid.toRows)
private def box17503_15_gram2345_run24 : Option (Grid 11) := box17503_15_gram2345_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run24_eq : (box17503_15_gram2345_run16.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183)) = box17503_15_gram2345_run24 := by decide +kernel

private def box17503_15_gram2345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run24.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254))).map Grid.toRows)
private def box17503_15_gram2345_run32 : Option (Grid 11) := box17503_15_gram2345_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run32_eq : (box17503_15_gram2345_run24.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254)) = box17503_15_gram2345_run32 := by decide +kernel

private def box17503_15_gram2345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run32.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a83254))).map Grid.toRows)
private def box17503_15_gram2345_run40 : Option (Grid 11) := box17503_15_gram2345_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run40_eq : (box17503_15_gram2345_run32.bind (run row17503Orientation.signs 8 0x93a891a8605491836571a9412130612093a891a86194a94191a83254)) = box17503_15_gram2345_run40 := by decide +kernel

private def box17503_15_gram2345_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_run40.bind (run row17503Orientation.signs 6 0x93a891a8605491836571a941))).map Grid.toRows)
private def box17503_15_gram2345_run48 : Option (Grid 11) := box17503_15_gram2345_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2345_run48_eq : (box17503_15_gram2345_run40.bind (run row17503Orientation.signs 6 0x93a891a8605491836571a941)) = box17503_15_gram2345_run48 := by decide +kernel

private theorem box17503_15_gram2345_run : box17503_15_gram2344_left.bind (run row17503Orientation.signs 54 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a3918384a1a38193814381a0814251a9418031) = box17503_15_gram2345_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a3918384a1a38193814381a0814251a9418031 box17503_15_gram2345_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a39183 box17503_15_gram2345_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a941 box17503_15_gram2345_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183 box17503_15_gram2345_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254 box17503_15_gram2345_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a8605491836571a9412130612093a891a86194a94191a83254 box17503_15_gram2345_run40_eq (box17503_15_gram2345_run48_eq))))))

private def box17503_15_gram2345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2345_run48 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram2345_left : Option (Grid 11) := box17503_15_gram2345_leftRows.map Grid.ofRows
private theorem box17503_15_gram2345_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2345_run48 0 0 1 10 (133563052548788) false = box17503_15_gram2345_left := by decide +kernel

private def box17503_15_gram2345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2345_run48 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram2345_right : Option (Grid 11) := box17503_15_gram2345_rightRows.map Grid.ofRows
private theorem box17503_15_gram2345_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2345_run48 0 0 1 10 (133563052548788) true = box17503_15_gram2345_right := by decide +kernel

private def box17503_15_gram2346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_left.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a890a850a843986194918432546054918384a154a1a981a0814251a94164506120))).map Grid.toRows)
private def box17503_15_gram2346_run0 : Option (Grid 11) := box17503_15_gram2346_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2346_run0_eq : (box17503_15_gram2345_left.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a890a850a843986194918432546054918384a154a1a981a0814251a94164506120)) = box17503_15_gram2346_run0 := by decide +kernel

private def box17503_15_gram2346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2346_run0.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a890a850a8439861949184325460549183))).map Grid.toRows)
private def box17503_15_gram2346_run8 : Option (Grid 11) := box17503_15_gram2346_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2346_run8_eq : (box17503_15_gram2346_run0.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a890a850a8439861949184325460549183)) = box17503_15_gram2346_run8 := by decide +kernel

private def box17503_15_gram2346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2346_run8.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a8))).map Grid.toRows)
private def box17503_15_gram2346_run16 : Option (Grid 11) := box17503_15_gram2346_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2346_run16_eq : (box17503_15_gram2346_run8.bind (run row17503Orientation.signs 8 0x40988094906292516051954192314031213095a891a851a8)) = box17503_15_gram2346_run16 := by decide +kernel

private def box17503_15_gram2346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2346_run16.bind (run row17503Orientation.signs 4 0x4098809490629251))).map Grid.toRows)
private def box17503_15_gram2346_run24 : Option (Grid 11) := box17503_15_gram2346_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2346_run24_eq : (box17503_15_gram2346_run16.bind (run row17503Orientation.signs 4 0x4098809490629251)) = box17503_15_gram2346_run24 := by decide +kernel

private theorem box17503_15_gram2346_run : box17503_15_gram2345_left.bind (run row17503Orientation.signs 28 0x40988094906292516051954192314031213095a891a851a890a850a843986194918432546054918384a154a1a981a0814251a94164506120) = box17503_15_gram2346_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40988094906292516051954192314031213095a891a851a890a850a843986194918432546054918384a154a1a981a0814251a94164506120 box17503_15_gram2346_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094906292516051954192314031213095a891a851a890a850a8439861949184325460549183 box17503_15_gram2346_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094906292516051954192314031213095a891a851a8 box17503_15_gram2346_run16_eq (box17503_15_gram2346_run24_eq)))

def box17503_15_gram2346 : Tree 11 := .close 28 0x40988094906292516051954192314031213095a891a851a890a850a843986194918432546054918384a154a1a981a0814251a94164506120
private theorem box17503_15_gram2346_checked : box17503_15_gram2346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2345_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2346_run (by decide +kernel)

private def box17503_15_gram2347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2345_right.bind (run row17503Orientation.signs 8 0x40988094906292516051405195419231213091a851a890a851a461943254605454a1a9416450))).map Grid.toRows)
private def box17503_15_gram2347_run0 : Option (Grid 11) := box17503_15_gram2347_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2347_run0_eq : (box17503_15_gram2345_right.bind (run row17503Orientation.signs 8 0x40988094906292516051405195419231213091a851a890a851a461943254605454a1a9416450)) = box17503_15_gram2347_run0 := by decide +kernel

private def box17503_15_gram2347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2347_run0.bind (run row17503Orientation.signs 8 0x40988094906292516051405195419231213091a851a8))).map Grid.toRows)
private def box17503_15_gram2347_run8 : Option (Grid 11) := box17503_15_gram2347_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2347_run8_eq : (box17503_15_gram2347_run0.bind (run row17503Orientation.signs 8 0x40988094906292516051405195419231213091a851a8)) = box17503_15_gram2347_run8 := by decide +kernel

private def box17503_15_gram2347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2347_run8.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_15_gram2347_run16 : Option (Grid 11) := box17503_15_gram2347_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2347_run16_eq : (box17503_15_gram2347_run8.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_15_gram2347_run16 := by decide +kernel

private theorem box17503_15_gram2347_run : box17503_15_gram2345_right.bind (run row17503Orientation.signs 19 0x40988094906292516051405195419231213091a851a890a851a461943254605454a1a9416450) = box17503_15_gram2347_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x40988094906292516051405195419231213091a851a890a851a461943254605454a1a9416450 box17503_15_gram2347_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906292516051405195419231213091a851a8 box17503_15_gram2347_run8_eq (box17503_15_gram2347_run16_eq))

def box17503_15_gram2347 : Tree 11 := .close 19 0x40988094906292516051405195419231213091a851a890a851a461943254605454a1a9416450
private theorem box17503_15_gram2347_checked : box17503_15_gram2347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2345_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2347_run (by decide +kernel)

def box17503_15_gram2345 : Tree 11 := .split 54 0x93a891a8605491836571a9412130612093a891a86194a94191a8325491834251a9416450213093a891a83254918365714251a941213093a832549183a94193a875a8918387a154a14081a94193a853a851a850a84398918487a3918384a1a38193814381a0814251a9418031 1 10 (133563052548788) box17503_15_gram2346 box17503_15_gram2347
private theorem box17503_15_gram2345_checked : box17503_15_gram2345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2344_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2345_run box17503_15_gram2345_left_eq box17503_15_gram2345_right_eq box17503_15_gram2346_checked box17503_15_gram2347_checked

private def box17503_15_gram2348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2344_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1a38193814381a08150814251a9418031))).map Grid.toRows)
private def box17503_15_gram2348_run0 : Option (Grid 11) := box17503_15_gram2348_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run0_eq : (box17503_15_gram2344_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1a38193814381a08150814251a9418031)) = box17503_15_gram2348_run0 := by decide +kernel

private def box17503_15_gram2348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1))).map Grid.toRows)
private def box17503_15_gram2348_run8 : Option (Grid 11) := box17503_15_gram2348_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run8_eq : (box17503_15_gram2348_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1)) = box17503_15_gram2348_run8 := by decide +kernel

private def box17503_15_gram2348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a8))).map Grid.toRows)
private def box17503_15_gram2348_run16 : Option (Grid 11) := box17503_15_gram2348_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run16_eq : (box17503_15_gram2348_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a8)) = box17503_15_gram2348_run16 := by decide +kernel

private def box17503_15_gram2348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a8))).map Grid.toRows)
private def box17503_15_gram2348_run24 : Option (Grid 11) := box17503_15_gram2348_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run24_eq : (box17503_15_gram2348_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a8)) = box17503_15_gram2348_run24 := by decide +kernel

private def box17503_15_gram2348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a86194))).map Grid.toRows)
private def box17503_15_gram2348_run32 : Option (Grid 11) := box17503_15_gram2348_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run32_eq : (box17503_15_gram2348_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a86194)) = box17503_15_gram2348_run32 := by decide +kernel

private def box17503_15_gram2348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a8619432546054918392436571))).map Grid.toRows)
private def box17503_15_gram2348_run40 : Option (Grid 11) := box17503_15_gram2348_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run40_eq : (box17503_15_gram2348_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a8619432546054918392436571)) = box17503_15_gram2348_run40 := by decide +kernel

private def box17503_15_gram2348_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450))).map Grid.toRows)
private def box17503_15_gram2348_run48 : Option (Grid 11) := box17503_15_gram2348_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run48_eq : (box17503_15_gram2348_run40.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450)) = box17503_15_gram2348_run48 := by decide +kernel

private def box17503_15_gram2348_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run48.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a8))).map Grid.toRows)
private def box17503_15_gram2348_run56 : Option (Grid 11) := box17503_15_gram2348_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run56_eq : (box17503_15_gram2348_run48.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a8)) = box17503_15_gram2348_run56 := by decide +kernel

private def box17503_15_gram2348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run56.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a46054))).map Grid.toRows)
private def box17503_15_gram2348_run64 : Option (Grid 11) := box17503_15_gram2348_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run64_eq : (box17503_15_gram2348_run56.bind (run row17503Orientation.signs 8 0x931093a890a891a49062a3919251a9419541a980918095a891a46054)) = box17503_15_gram2348_run64 := by decide +kernel

private def box17503_15_gram2348_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2348_run64.bind (run row17503Orientation.signs 6 0x931093a890a891a49062a391))).map Grid.toRows)
private def box17503_15_gram2348_run72 : Option (Grid 11) := box17503_15_gram2348_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2348_run72_eq : (box17503_15_gram2348_run64.bind (run row17503Orientation.signs 6 0x931093a890a891a49062a391)) = box17503_15_gram2348_run72 := by decide +kernel

private theorem box17503_15_gram2348_run : box17503_15_gram2344_right.bind (run row17503Orientation.signs 78 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1a38193814381a08150814251a9418031) = box17503_15_gram2348_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1a38193814381a08150814251a9418031 box17503_15_gram2348_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1 box17503_15_gram2348_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a8 box17503_15_gram2348_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a8 box17503_15_gram2348_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a86194 box17503_15_gram2348_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a8619432546054918392436571 box17503_15_gram2348_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450 box17503_15_gram2348_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a8 box17503_15_gram2348_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a890a891a49062a3919251a9419541a980918095a891a46054 box17503_15_gram2348_run64_eq (box17503_15_gram2348_run72_eq)))))))))

def box17503_15_gram2348 : Tree 11 := .close 78 0x931093a890a891a49062a3919251a9419541a980918095a891a460549062657192519541a980918091a890a861946054906265719251a94195416450213091a86194325460549183924365714251a94164502130612093a891a861943254918342514051a9416450213093a832546054918354a165714051a94193a853a851a850a8439861949184918384a1a38193814381a08150814251a9418031
private theorem box17503_15_gram2348_checked : box17503_15_gram2348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2344_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2348_run (by decide +kernel)

def box17503_15_gram2344 : Tree 11 := .split 15 0x91839381918393819183938175a887a5918375a154a195a851a8918484a1 1 8 (189161105121101) box17503_15_gram2345 box17503_15_gram2348
private theorem box17503_15_gram2344_checked : box17503_15_gram2344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2322_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2344_run box17503_15_gram2344_left_eq box17503_15_gram2344_right_eq box17503_15_gram2345_checked box17503_15_gram2348_checked

def box17503_15_gram2322 : Tree 11 := .split 1 0x9041 8 10 (-16915968338578) box17503_15_gram2323 box17503_15_gram2344
theorem box17503_15_gram2322_checked : box17503_15_gram2322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2321_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2322_run box17503_15_gram2322_left_eq box17503_15_gram2322_right_eq box17503_15_gram2323_checked box17503_15_gram2344_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
