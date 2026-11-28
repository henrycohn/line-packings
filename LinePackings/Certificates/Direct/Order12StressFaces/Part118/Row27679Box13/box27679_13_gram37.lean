module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_13_gram37_run : box27679_13_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram15_right

private def box27679_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram15_right 0 0 3 4 (96238156907229) false).map Grid.toRows)
private def box27679_13_gram37_left : Option (Grid 12) := box27679_13_gram37_leftRows.map Grid.ofRows
private theorem box27679_13_gram37_left_eq : splitChild? row27679Orientation.signs box27679_13_gram15_right 0 0 3 4 (96238156907229) false = box27679_13_gram37_left := by decide +kernel

private def box27679_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram15_right 0 0 3 4 (96238156907229) true).map Grid.toRows)
private def box27679_13_gram37_right : Option (Grid 12) := box27679_13_gram37_rightRows.map Grid.ofRows
private theorem box27679_13_gram37_right_eq : splitChild? row27679Orientation.signs box27679_13_gram15_right 0 0 3 4 (96238156907229) true = box27679_13_gram37_right := by decide +kernel

private def box27679_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram37_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_13_gram38_run0 : Option (Grid 12) := box27679_13_gram38_run0Rows.map Grid.ofRows
private theorem box27679_13_gram38_run0_eq : (box27679_13_gram37_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_13_gram38_run0 := by decide +kernel

private theorem box27679_13_gram38_run : box27679_13_gram37_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_13_gram38_run0 :=
  box27679_13_gram38_run0_eq

def box27679_13_gram38 : Tree 12 := .close 2 0x10959143
private theorem box27679_13_gram38_checked : box27679_13_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram38_run (by decide +kernel)

private def box27679_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram37_right.bind (run row27679Orientation.signs 6 0xb193b083b364914380434031))).map Grid.toRows)
private def box27679_13_gram39_run0 : Option (Grid 12) := box27679_13_gram39_run0Rows.map Grid.ofRows
private theorem box27679_13_gram39_run0_eq : (box27679_13_gram37_right.bind (run row27679Orientation.signs 6 0xb193b083b364914380434031)) = box27679_13_gram39_run0 := by decide +kernel

private theorem box27679_13_gram39_run : box27679_13_gram37_right.bind (run row27679Orientation.signs 6 0xb193b083b364914380434031) = box27679_13_gram39_run0 :=
  box27679_13_gram39_run0_eq

private def box27679_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram39_run0 0 0 1 7 (-45020725261170) false).map Grid.toRows)
private def box27679_13_gram39_left : Option (Grid 12) := box27679_13_gram39_leftRows.map Grid.ofRows
private theorem box27679_13_gram39_left_eq : splitChild? row27679Orientation.signs box27679_13_gram39_run0 0 0 1 7 (-45020725261170) false = box27679_13_gram39_left := by decide +kernel

private def box27679_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram39_run0 0 0 1 7 (-45020725261170) true).map Grid.toRows)
private def box27679_13_gram39_right : Option (Grid 12) := box27679_13_gram39_rightRows.map Grid.ofRows
private theorem box27679_13_gram39_right_eq : splitChild? row27679Orientation.signs box27679_13_gram39_run0 0 0 1 7 (-45020725261170) true = box27679_13_gram39_right := by decide +kernel

private theorem box27679_13_gram40_run : box27679_13_gram39_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram39_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram39_left

private def box27679_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram39_left 0 0 3 4 (111457536298099) false).map Grid.toRows)
private def box27679_13_gram40_left : Option (Grid 12) := box27679_13_gram40_leftRows.map Grid.ofRows
private theorem box27679_13_gram40_left_eq : splitChild? row27679Orientation.signs box27679_13_gram39_left 0 0 3 4 (111457536298099) false = box27679_13_gram40_left := by decide +kernel

private def box27679_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram39_left 0 0 3 4 (111457536298099) true).map Grid.toRows)
private def box27679_13_gram40_right : Option (Grid 12) := box27679_13_gram40_rightRows.map Grid.ofRows
private theorem box27679_13_gram40_right_eq : splitChild? row27679Orientation.signs box27679_13_gram39_left 0 0 3 4 (111457536298099) true = box27679_13_gram40_right := by decide +kernel

private def box27679_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram40_left.bind (run row27679Orientation.signs 32 0x4063607276816081705186b9819398537581754185baa8b7b5966195b593549381939843b6435043b7819571857197418541754153419840b740b1966194b084b36464935493b1939143b0438043643154314031))).map Grid.toRows)
private def box27679_13_gram41_run0 : Option (Grid 12) := box27679_13_gram41_run0Rows.map Grid.ofRows
private theorem box27679_13_gram41_run0_eq : (box27679_13_gram40_left.bind (run row27679Orientation.signs 32 0x4063607276816081705186b9819398537581754185baa8b7b5966195b593549381939843b6435043b7819571857197418541754153419840b740b1966194b084b36464935493b1939143b0438043643154314031)) = box27679_13_gram41_run0 := by decide +kernel

private def box27679_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram41_run0.bind (run row27679Orientation.signs 10 0x4063607276816081705186b98193985375817541))).map Grid.toRows)
private def box27679_13_gram41_run32 : Option (Grid 12) := box27679_13_gram41_run32Rows.map Grid.ofRows
private theorem box27679_13_gram41_run32_eq : (box27679_13_gram41_run0.bind (run row27679Orientation.signs 10 0x4063607276816081705186b98193985375817541)) = box27679_13_gram41_run32 := by decide +kernel

private theorem box27679_13_gram41_run : box27679_13_gram40_left.bind (run row27679Orientation.signs 42 0x4063607276816081705186b9819398537581754185baa8b7b5966195b593549381939843b6435043b7819571857197418541754153419840b740b1966194b084b36464935493b1939143b0438043643154314031) = box27679_13_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x4063607276816081705186b9819398537581754185baa8b7b5966195b593549381939843b6435043b7819571857197418541754153419840b740b1966194b084b36464935493b1939143b0438043643154314031 box27679_13_gram41_run0_eq (box27679_13_gram41_run32_eq)

def box27679_13_gram41 : Tree 12 := .close 42 0x4063607276816081705186b9819398537581754185baa8b7b5966195b593549381939843b6435043b7819571857197418541754153419840b740b1966194b084b36464935493b1939143b0438043643154314031
private theorem box27679_13_gram41_checked : box27679_13_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram41_run (by decide +kernel)

private def box27679_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b1936043b781b741b384b1939143904350434031))).map Grid.toRows)
private def box27679_13_gram42_run0 : Option (Grid 12) := box27679_13_gram42_run0Rows.map Grid.ofRows
private theorem box27679_13_gram42_run0_eq : (box27679_13_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b1936043b781b741b384b1939143904350434031)) = box27679_13_gram42_run0 := by decide +kernel

private theorem box27679_13_gram42_run : box27679_13_gram40_right.bind (run row27679Orientation.signs 12 0xa187a8b7b1936043b781b741b384b1939143904350434031) = box27679_13_gram42_run0 :=
  box27679_13_gram42_run0_eq

private def box27679_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram42_run0 0 0 1 7 (-53689941840591) false).map Grid.toRows)
private def box27679_13_gram42_left : Option (Grid 12) := box27679_13_gram42_leftRows.map Grid.ofRows
private theorem box27679_13_gram42_left_eq : splitChild? row27679Orientation.signs box27679_13_gram42_run0 0 0 1 7 (-53689941840591) false = box27679_13_gram42_left := by decide +kernel

private def box27679_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram42_run0 0 0 1 7 (-53689941840591) true).map Grid.toRows)
private def box27679_13_gram42_right : Option (Grid 12) := box27679_13_gram42_rightRows.map Grid.ofRows
private theorem box27679_13_gram42_right_eq : splitChild? row27679Orientation.signs box27679_13_gram42_run0 0 0 1 7 (-53689941840591) true = box27679_13_gram42_right := by decide +kernel

private def box27679_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram42_left.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7a387a187a395a09575a3a091a971a8715471a490a387a187a395a095a8b475a3a091a971a471a0517031a397a387a187a695a175807395719741754173417041))).map Grid.toRows)
private def box27679_13_gram43_run0 : Option (Grid 12) := box27679_13_gram43_run0Rows.map Grid.ofRows
private theorem box27679_13_gram43_run0_eq : (box27679_13_gram42_left.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7a387a187a395a09575a3a091a971a8715471a490a387a187a395a095a8b475a3a091a971a471a0517031a397a387a187a695a175807395719741754173417041)) = box27679_13_gram43_run0 := by decide +kernel

private def box27679_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_run0.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7))).map Grid.toRows)
private def box27679_13_gram43_run32 : Option (Grid 12) := box27679_13_gram43_run32Rows.map Grid.ofRows
private theorem box27679_13_gram43_run32_eq : (box27679_13_gram43_run0.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7)) = box27679_13_gram43_run32 := by decide +kernel

private def box27679_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_run32.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031))).map Grid.toRows)
private def box27679_13_gram43_run64 : Option (Grid 12) := box27679_13_gram43_run64Rows.map Grid.ofRows
private theorem box27679_13_gram43_run64_eq : (box27679_13_gram43_run32.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031)) = box27679_13_gram43_run64 := by decide +kernel

private def box27679_13_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_run64.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087))).map Grid.toRows)
private def box27679_13_gram43_run96 : Option (Grid 12) := box27679_13_gram43_run96Rows.map Grid.ofRows
private theorem box27679_13_gram43_run96_eq : (box27679_13_gram43_run64.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087)) = box27679_13_gram43_run96 := by decide +kernel

private def box27679_13_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_run96.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471))).map Grid.toRows)
private def box27679_13_gram43_run128 : Option (Grid 12) := box27679_13_gram43_run128Rows.map Grid.ofRows
private theorem box27679_13_gram43_run128_eq : (box27679_13_gram43_run96.bind (run row27679Orientation.signs 32 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471)) = box27679_13_gram43_run128 := by decide +kernel

private def box27679_13_gram43_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_run128.bind (run row27679Orientation.signs 27 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a1748193))).map Grid.toRows)
private def box27679_13_gram43_run160 : Option (Grid 12) := box27679_13_gram43_run160Rows.map Grid.ofRows
private theorem box27679_13_gram43_run160_eq : (box27679_13_gram43_run128.bind (run row27679Orientation.signs 27 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a1748193)) = box27679_13_gram43_run160 := by decide +kernel

private theorem box27679_13_gram43_run : box27679_13_gram42_left.bind (run row27679Orientation.signs 187 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7a387a187a395a09575a3a091a971a8715471a490a387a187a395a095a8b475a3a091a971a471a0517031a397a387a187a695a175807395719741754173417041) = box27679_13_gram43_run160 :=
  run_from_eq row27679Orientation.signs 32 155 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7a387a187a395a09575a3a091a971a8715471a490a387a187a395a095a8b475a3a091a971a471a0517031a397a387a187a695a175807395719741754173417041 box27679_13_gram43_run0_eq (run_from_eq row27679Orientation.signs 32 123 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7 box27679_13_gram43_run32_eq (run_from_eq row27679Orientation.signs 32 91 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031 box27679_13_gram43_run64_eq (run_from_eq row27679Orientation.signs 32 59 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087 box27679_13_gram43_run96_eq (run_from_eq row27679Orientation.signs 32 27 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471 box27679_13_gram43_run128_eq (box27679_13_gram43_run160_eq)))))

private def box27679_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram43_run160 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram43_left : Option (Grid 12) := box27679_13_gram43_leftRows.map Grid.ofRows
private theorem box27679_13_gram43_left_eq : splitChild? row27679Orientation.signs box27679_13_gram43_run160 0 0 3 4 (119067225993534) false = box27679_13_gram43_left := by decide +kernel

private def box27679_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram43_run160 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram43_right : Option (Grid 12) := box27679_13_gram43_rightRows.map Grid.ofRows
private theorem box27679_13_gram43_right_eq : splitChild? row27679Orientation.signs box27679_13_gram43_run160 0 0 3 4 (119067225993534) true = box27679_13_gram43_right := by decide +kernel

private def box27679_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_left.bind (run row27679Orientation.signs 12 0xb09660b4b084b0649043804360727681705164314031b640))).map Grid.toRows)
private def box27679_13_gram44_run0 : Option (Grid 12) := box27679_13_gram44_run0Rows.map Grid.ofRows
private theorem box27679_13_gram44_run0_eq : (box27679_13_gram43_left.bind (run row27679Orientation.signs 12 0xb09660b4b084b0649043804360727681705164314031b640)) = box27679_13_gram44_run0 := by decide +kernel

private theorem box27679_13_gram44_run : box27679_13_gram43_left.bind (run row27679Orientation.signs 12 0xb09660b4b084b0649043804360727681705164314031b640) = box27679_13_gram44_run0 :=
  box27679_13_gram44_run0_eq

def box27679_13_gram44 : Tree 12 := .close 12 0xb09660b4b084b0649043804360727681705164314031b640
private theorem box27679_13_gram44_checked : box27679_13_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram44_run (by decide +kernel)

private def box27679_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram43_right.bind (run row27679Orientation.signs 13 0xb09660b4b084b06490438043607276817051403164b0b490b640))).map Grid.toRows)
private def box27679_13_gram45_run0 : Option (Grid 12) := box27679_13_gram45_run0Rows.map Grid.ofRows
private theorem box27679_13_gram45_run0_eq : (box27679_13_gram43_right.bind (run row27679Orientation.signs 13 0xb09660b4b084b06490438043607276817051403164b0b490b640)) = box27679_13_gram45_run0 := by decide +kernel

private theorem box27679_13_gram45_run : box27679_13_gram43_right.bind (run row27679Orientation.signs 13 0xb09660b4b084b06490438043607276817051403164b0b490b640) = box27679_13_gram45_run0 :=
  box27679_13_gram45_run0_eq

def box27679_13_gram45 : Tree 12 := .close 13 0xb09660b4b084b06490438043607276817051403164b0b490b640
private theorem box27679_13_gram45_checked : box27679_13_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram45_run (by decide +kernel)

def box27679_13_gram43 : Tree 12 := .split 187 0x86b984a761a56485b084a174b06481939853984380436072768175817051a490864085ba86b9b5a984a7a187a08761a5b084a17481939853984380436072768175815481a871b5718571a05180517051a490a94085ba86b9b5a984a7a187a08761a5a174819398539843b64380437581a871b571a471a0517051a490a94085bab5a984a7b1a7a187a0878695a174819398438043b78175815081a871b5718571a471a0517051a490a94085bab5a984a7b1a7a187a087b184a17475a3819398438043b781a971a871b571a4718471a05170515031a49084a7a187a087a395a095b184a17475a3819398438043b781a971705153415031a490984084a7a187a087819380435471705153415031a490984084a7a087a395a09575a38043a97154715341a49084a7a087b18475a3804354715341a49084a7a387a187a395a09575a3a091a971a8715471a490a387a187a395a095a8b475a3a091a971a471a0517031a397a387a187a695a175807395719741754173417041 3 4 (119067225993534) box27679_13_gram44 box27679_13_gram45
private theorem box27679_13_gram43_checked : box27679_13_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram43_run box27679_13_gram43_left_eq box27679_13_gram43_right_eq box27679_13_gram44_checked box27679_13_gram45_checked

private def box27679_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram42_right.bind (run row27679Orientation.signs 25 0x85bab5a984a7a971a871b571a17475a3a490a395a095a091b781a971a051a397a387a187a8b4b1749571a471547197417341))).map Grid.toRows)
private def box27679_13_gram46_run0 : Option (Grid 12) := box27679_13_gram46_run0Rows.map Grid.ofRows
private theorem box27679_13_gram46_run0_eq : (box27679_13_gram42_right.bind (run row27679Orientation.signs 25 0x85bab5a984a7a971a871b571a17475a3a490a395a095a091b781a971a051a397a387a187a8b4b1749571a471547197417341)) = box27679_13_gram46_run0 := by decide +kernel

private theorem box27679_13_gram46_run : box27679_13_gram42_right.bind (run row27679Orientation.signs 25 0x85bab5a984a7a971a871b571a17475a3a490a395a095a091b781a971a051a397a387a187a8b4b1749571a471547197417341) = box27679_13_gram46_run0 :=
  box27679_13_gram46_run0_eq

private def box27679_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram46_run0 0 0 3 4 (119067225993534) false).map Grid.toRows)
private def box27679_13_gram46_left : Option (Grid 12) := box27679_13_gram46_leftRows.map Grid.ofRows
private theorem box27679_13_gram46_left_eq : splitChild? row27679Orientation.signs box27679_13_gram46_run0 0 0 3 4 (119067225993534) false = box27679_13_gram46_left := by decide +kernel

private def box27679_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram46_run0 0 0 3 4 (119067225993534) true).map Grid.toRows)
private def box27679_13_gram46_right : Option (Grid 12) := box27679_13_gram46_rightRows.map Grid.ofRows
private theorem box27679_13_gram46_right_eq : splitChild? row27679Orientation.signs box27679_13_gram46_run0 0 0 3 4 (119067225993534) true = box27679_13_gram46_right := by decide +kernel

private def box27679_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram46_left.bind (run row27679Orientation.signs 19 0x70627681608186b961a5a69586958193984398719571847197417031b6439143814380436043))).map Grid.toRows)
private def box27679_13_gram47_run0 : Option (Grid 12) := box27679_13_gram47_run0Rows.map Grid.ofRows
private theorem box27679_13_gram47_run0_eq : (box27679_13_gram46_left.bind (run row27679Orientation.signs 19 0x70627681608186b961a5a69586958193984398719571847197417031b6439143814380436043)) = box27679_13_gram47_run0 := by decide +kernel

private theorem box27679_13_gram47_run : box27679_13_gram46_left.bind (run row27679Orientation.signs 19 0x70627681608186b961a5a69586958193984398719571847197417031b6439143814380436043) = box27679_13_gram47_run0 :=
  box27679_13_gram47_run0_eq

def box27679_13_gram47 : Tree 12 := .close 19 0x70627681608186b961a5a69586958193984398719571847197417031b6439143814380436043
private theorem box27679_13_gram47_checked : box27679_13_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram47_run (by decide +kernel)

private def box27679_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram46_right.bind (run row27679Orientation.signs 32 0xb096b695b084b064804360727681b57186b9b5a984a761a5a695869575a3b193a1938193985398436043b781a971957197417031a4909840a387a187a395b384b0846493b6439143814390438043734153414031))).map Grid.toRows)
private def box27679_13_gram48_run0 : Option (Grid 12) := box27679_13_gram48_run0Rows.map Grid.ofRows
private theorem box27679_13_gram48_run0_eq : (box27679_13_gram46_right.bind (run row27679Orientation.signs 32 0xb096b695b084b064804360727681b57186b9b5a984a761a5a695869575a3b193a1938193985398436043b781a971957197417031a4909840a387a187a395b384b0846493b6439143814390438043734153414031)) = box27679_13_gram48_run0 := by decide +kernel

private def box27679_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram48_run0.bind (run row27679Orientation.signs 10 0xb096b695b084b064804360727681b57186b9b5a9))).map Grid.toRows)
private def box27679_13_gram48_run32 : Option (Grid 12) := box27679_13_gram48_run32Rows.map Grid.ofRows
private theorem box27679_13_gram48_run32_eq : (box27679_13_gram48_run0.bind (run row27679Orientation.signs 10 0xb096b695b084b064804360727681b57186b9b5a9)) = box27679_13_gram48_run32 := by decide +kernel

private theorem box27679_13_gram48_run : box27679_13_gram46_right.bind (run row27679Orientation.signs 42 0xb096b695b084b064804360727681b57186b9b5a984a761a5a695869575a3b193a1938193985398436043b781a971957197417031a4909840a387a187a395b384b0846493b6439143814390438043734153414031) = box27679_13_gram48_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0xb096b695b084b064804360727681b57186b9b5a984a761a5a695869575a3b193a1938193985398436043b781a971957197417031a4909840a387a187a395b384b0846493b6439143814390438043734153414031 box27679_13_gram48_run0_eq (box27679_13_gram48_run32_eq)

def box27679_13_gram48 : Tree 12 := .close 42 0xb096b695b084b064804360727681b57186b9b5a984a761a5a695869575a3b193a1938193985398436043b781a971957197417031a4909840a387a187a395b384b0846493b6439143814390438043734153414031
private theorem box27679_13_gram48_checked : box27679_13_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram48_run (by decide +kernel)

def box27679_13_gram46 : Tree 12 := .split 25 0x85bab5a984a7a971a871b571a17475a3a490a395a095a091b781a971a051a397a387a187a8b4b1749571a471547197417341 3 4 (119067225993534) box27679_13_gram47 box27679_13_gram48
private theorem box27679_13_gram46_checked : box27679_13_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram46_run box27679_13_gram46_left_eq box27679_13_gram46_right_eq box27679_13_gram47_checked box27679_13_gram48_checked

def box27679_13_gram42 : Tree 12 := .split 12 0xa187a8b7b1936043b781b741b384b1939143904350434031 1 7 (-53689941840591) box27679_13_gram43 box27679_13_gram46
private theorem box27679_13_gram42_checked : box27679_13_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram42_run box27679_13_gram42_left_eq box27679_13_gram42_right_eq box27679_13_gram43_checked box27679_13_gram46_checked

def box27679_13_gram40 : Tree 12 := .split 0 0x0 3 4 (111457536298099) box27679_13_gram41 box27679_13_gram42
private theorem box27679_13_gram40_checked : box27679_13_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram40_run box27679_13_gram40_left_eq box27679_13_gram40_right_eq box27679_13_gram41_checked box27679_13_gram42_checked

private def box27679_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram39_right.bind (run row27679Orientation.signs 17 0x97a185baa471a051b541a8b7b1a7a187b781a8b7b174a1745043b78184715471b741))).map Grid.toRows)
private def box27679_13_gram49_run0 : Option (Grid 12) := box27679_13_gram49_run0Rows.map Grid.ofRows
private theorem box27679_13_gram49_run0_eq : (box27679_13_gram39_right.bind (run row27679Orientation.signs 17 0x97a185baa471a051b541a8b7b1a7a187b781a8b7b174a1745043b78184715471b741)) = box27679_13_gram49_run0 := by decide +kernel

private theorem box27679_13_gram49_run : box27679_13_gram39_right.bind (run row27679Orientation.signs 17 0x97a185baa471a051b541a8b7b1a7a187b781a8b7b174a1745043b78184715471b741) = box27679_13_gram49_run0 :=
  box27679_13_gram49_run0_eq

private def box27679_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram49_run0 0 0 3 4 (111457536298099) false).map Grid.toRows)
private def box27679_13_gram49_left : Option (Grid 12) := box27679_13_gram49_leftRows.map Grid.ofRows
private theorem box27679_13_gram49_left_eq : splitChild? row27679Orientation.signs box27679_13_gram49_run0 0 0 3 4 (111457536298099) false = box27679_13_gram49_left := by decide +kernel

private def box27679_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram49_run0 0 0 3 4 (111457536298099) true).map Grid.toRows)
private def box27679_13_gram49_right : Option (Grid 12) := box27679_13_gram49_rightRows.map Grid.ofRows
private theorem box27679_13_gram49_right_eq : splitChild? row27679Orientation.signs box27679_13_gram49_run0 0 0 3 4 (111457536298099) true = box27679_13_gram49_right := by decide +kernel

private def box27679_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram49_left.bind (run row27679Orientation.signs 13 0x758185bab596819398539843b571957175419840549391438043))).map Grid.toRows)
private def box27679_13_gram50_run0 : Option (Grid 12) := box27679_13_gram50_run0Rows.map Grid.ofRows
private theorem box27679_13_gram50_run0_eq : (box27679_13_gram49_left.bind (run row27679Orientation.signs 13 0x758185bab596819398539843b571957175419840549391438043)) = box27679_13_gram50_run0 := by decide +kernel

private theorem box27679_13_gram50_run : box27679_13_gram49_left.bind (run row27679Orientation.signs 13 0x758185bab596819398539843b571957175419840549391438043) = box27679_13_gram50_run0 :=
  box27679_13_gram50_run0_eq

def box27679_13_gram50 : Tree 12 := .close 13 0x758185bab596819398539843b571957175419840549391438043
private theorem box27679_13_gram50_checked : box27679_13_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram50_run (by decide +kernel)

private def box27679_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram49_right.bind (run row27679Orientation.signs 32 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a984a7a095a174817450435481b5719571a490a94085bab5a984a7a095b593b19397a1a0917581a97195718571974175415031a490b38454939143904353414031))).map Grid.toRows)
private def box27679_13_gram51_run0 : Option (Grid 12) := box27679_13_gram51_run0Rows.map Grid.ofRows
private theorem box27679_13_gram51_run0_eq : (box27679_13_gram49_right.bind (run row27679Orientation.signs 32 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a984a7a095a174817450435481b5719571a490a94085bab5a984a7a095b593b19397a1a0917581a97195718571974175415031a490b38454939143904353414031)) = box27679_13_gram51_run0 := by decide +kernel

private def box27679_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram51_run0.bind (run row27679Orientation.signs 29 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a9))).map Grid.toRows)
private def box27679_13_gram51_run32 : Option (Grid 12) := box27679_13_gram51_run32Rows.map Grid.ofRows
private theorem box27679_13_gram51_run32_eq : (box27679_13_gram51_run0.bind (run row27679Orientation.signs 29 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a9)) = box27679_13_gram51_run32 := by decide +kernel

private theorem box27679_13_gram51_run : box27679_13_gram49_right.bind (run row27679Orientation.signs 61 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a984a7a095a174817450435481b5719571a490a94085bab5a984a7a095b593b19397a1a0917581a97195718571974175415031a490b38454939143904353414031) = box27679_13_gram51_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a984a7a095a174817450435481b5719571a490a94085bab5a984a7a095b593b19397a1a0917581a97195718571974175415031a490b38454939143904353414031 box27679_13_gram51_run0_eq (box27679_13_gram51_run32_eq)

def box27679_13_gram51 : Tree 12 := .close 61 0xa481a871a4718431a490813084a7a187a174817481939083984380438031a4909840a09884a781749853814380438471a0519841a49085bab5a984a7a095a174817450435481b5719571a490a94085bab5a984a7a095b593b19397a1a0917581a97195718571974175415031a490b38454939143904353414031
private theorem box27679_13_gram51_checked : box27679_13_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram51_run (by decide +kernel)

def box27679_13_gram49 : Tree 12 := .split 17 0x97a185baa471a051b541a8b7b1a7a187b781a8b7b174a1745043b78184715471b741 3 4 (111457536298099) box27679_13_gram50 box27679_13_gram51
private theorem box27679_13_gram49_checked : box27679_13_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram49_run box27679_13_gram49_left_eq box27679_13_gram49_right_eq box27679_13_gram50_checked box27679_13_gram51_checked

def box27679_13_gram39 : Tree 12 := .split 6 0xb193b083b364914380434031 1 7 (-45020725261170) box27679_13_gram40 box27679_13_gram49
private theorem box27679_13_gram39_checked : box27679_13_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram39_run box27679_13_gram39_left_eq box27679_13_gram39_right_eq box27679_13_gram40_checked box27679_13_gram49_checked

def box27679_13_gram37 : Tree 12 := .split 0 0x0 3 4 (96238156907229) box27679_13_gram38 box27679_13_gram39
theorem box27679_13_gram37_checked : box27679_13_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram37_run box27679_13_gram37_left_eq box27679_13_gram37_right_eq box27679_13_gram38_checked box27679_13_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
