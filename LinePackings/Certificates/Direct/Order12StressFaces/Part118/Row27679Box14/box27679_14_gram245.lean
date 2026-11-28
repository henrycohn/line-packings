module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram229_right.bind (run row27679Orientation.signs 29 0x85ba75a3a387a8b4b571a471a187a8b4a4715471a187a8b475a3a471a387a187a17575a3a8b7a397a387a0877653b78198719571974173417031))).map Grid.toRows)
private def box27679_14_gram245_run0 : Option (Grid 12) := box27679_14_gram245_run0Rows.map Grid.ofRows
private theorem box27679_14_gram245_run0_eq : (box27679_14_gram229_right.bind (run row27679Orientation.signs 29 0x85ba75a3a387a8b4b571a471a187a8b4a4715471a187a8b475a3a471a387a187a17575a3a8b7a397a387a0877653b78198719571974173417031)) = box27679_14_gram245_run0 := by decide +kernel

private theorem box27679_14_gram245_run : box27679_14_gram229_right.bind (run row27679Orientation.signs 29 0x85ba75a3a387a8b4b571a471a187a8b4a4715471a187a8b475a3a471a387a187a17575a3a8b7a397a387a0877653b78198719571974173417031) = box27679_14_gram245_run0 :=
  box27679_14_gram245_run0_eq

private def box27679_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram245_run0 0 0 3 4 (140686101460199) false).map Grid.toRows)
private def box27679_14_gram245_left : Option (Grid 12) := box27679_14_gram245_leftRows.map Grid.ofRows
private theorem box27679_14_gram245_left_eq : splitChild? row27679Orientation.signs box27679_14_gram245_run0 0 0 3 4 (140686101460199) false = box27679_14_gram245_left := by decide +kernel

private def box27679_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram245_run0 0 0 3 4 (140686101460199) true).map Grid.toRows)
private def box27679_14_gram245_right : Option (Grid 12) := box27679_14_gram245_rightRows.map Grid.ofRows
private theorem box27679_14_gram245_right_eq : splitChild? row27679Orientation.signs box27679_14_gram245_run0 0 0 3 4 (140686101460199) true = box27679_14_gram245_right := by decide +kernel

private def box27679_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram245_left.bind (run row27679Orientation.signs 12 0xa197a895957185719741a973817398439143904373414031))).map Grid.toRows)
private def box27679_14_gram246_run0 : Option (Grid 12) := box27679_14_gram246_run0Rows.map Grid.ofRows
private theorem box27679_14_gram246_run0_eq : (box27679_14_gram245_left.bind (run row27679Orientation.signs 12 0xa197a895957185719741a973817398439143904373414031)) = box27679_14_gram246_run0 := by decide +kernel

private theorem box27679_14_gram246_run : box27679_14_gram245_left.bind (run row27679Orientation.signs 12 0xa197a895957185719741a973817398439143904373414031) = box27679_14_gram246_run0 :=
  box27679_14_gram246_run0_eq

private def box27679_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram246_run0 0 0 1 7 (-66836325820299) false).map Grid.toRows)
private def box27679_14_gram246_left : Option (Grid 12) := box27679_14_gram246_leftRows.map Grid.ofRows
private theorem box27679_14_gram246_left_eq : splitChild? row27679Orientation.signs box27679_14_gram246_run0 0 0 1 7 (-66836325820299) false = box27679_14_gram246_left := by decide +kernel

private def box27679_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram246_run0 0 0 1 7 (-66836325820299) true).map Grid.toRows)
private def box27679_14_gram246_right : Option (Grid 12) := box27679_14_gram246_rightRows.map Grid.ofRows
private theorem box27679_14_gram246_right_eq : splitChild? row27679Orientation.signs box27679_14_gram246_run0 0 0 1 7 (-66836325820299) true = box27679_14_gram246_right := by decide +kernel

private def box27679_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram246_left.bind (run row27679Orientation.signs 28 0x84a7b671a471b490a4903270a0976175b08475a3a0738073763270313270a397a1976197a387a187b08381738073a8719871974173417041))).map Grid.toRows)
private def box27679_14_gram247_run0 : Option (Grid 12) := box27679_14_gram247_run0Rows.map Grid.ofRows
private theorem box27679_14_gram247_run0_eq : (box27679_14_gram246_left.bind (run row27679Orientation.signs 28 0x84a7b671a471b490a4903270a0976175b08475a3a0738073763270313270a397a1976197a387a187b08381738073a8719871974173417041)) = box27679_14_gram247_run0 := by decide +kernel

private theorem box27679_14_gram247_run : box27679_14_gram246_left.bind (run row27679Orientation.signs 28 0x84a7b671a471b490a4903270a0976175b08475a3a0738073763270313270a397a1976197a387a187b08381738073a8719871974173417041) = box27679_14_gram247_run0 :=
  box27679_14_gram247_run0_eq

private def box27679_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram247_run0 0 0 3 4 (138336257421788) false).map Grid.toRows)
private def box27679_14_gram247_left : Option (Grid 12) := box27679_14_gram247_leftRows.map Grid.ofRows
private theorem box27679_14_gram247_left_eq : splitChild? row27679Orientation.signs box27679_14_gram247_run0 0 0 3 4 (138336257421788) false = box27679_14_gram247_left := by decide +kernel

private def box27679_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram247_run0 0 0 3 4 (138336257421788) true).map Grid.toRows)
private def box27679_14_gram247_right : Option (Grid 12) := box27679_14_gram247_rightRows.map Grid.ofRows
private theorem box27679_14_gram247_right_eq : splitChild? row27679Orientation.signs box27679_14_gram247_run0 0 0 3 4 (138336257421788) true = box27679_14_gram247_right := by decide +kernel

private def box27679_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram247_left.bind (run row27679Orientation.signs 32 0xb084b0648073607270627681b490649086b960b961a5b084b06481939873a673807360727632b68176818671647197417031327086b961a581939873a6739843914390437632734170414031))).map Grid.toRows)
private def box27679_14_gram248_run0 : Option (Grid 12) := box27679_14_gram248_run0Rows.map Grid.ofRows
private theorem box27679_14_gram248_run0_eq : (box27679_14_gram247_left.bind (run row27679Orientation.signs 32 0xb084b0648073607270627681b490649086b960b961a5b084b06481939873a673807360727632b68176818671647197417031327086b961a581939873a6739843914390437632734170414031)) = box27679_14_gram248_run0 := by decide +kernel

private def box27679_14_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram248_run0.bind (run row27679Orientation.signs 6 0xb084b0648073607270627681))).map Grid.toRows)
private def box27679_14_gram248_run32 : Option (Grid 12) := box27679_14_gram248_run32Rows.map Grid.ofRows
private theorem box27679_14_gram248_run32_eq : (box27679_14_gram248_run0.bind (run row27679Orientation.signs 6 0xb084b0648073607270627681)) = box27679_14_gram248_run32 := by decide +kernel

private theorem box27679_14_gram248_run : box27679_14_gram247_left.bind (run row27679Orientation.signs 38 0xb084b0648073607270627681b490649086b960b961a5b084b06481939873a673807360727632b68176818671647197417031327086b961a581939873a6739843914390437632734170414031) = box27679_14_gram248_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xb084b0648073607270627681b490649086b960b961a5b084b06481939873a673807360727632b68176818671647197417031327086b961a581939873a6739843914390437632734170414031 box27679_14_gram248_run0_eq (box27679_14_gram248_run32_eq)

def box27679_14_gram248 : Tree 12 := .close 38 0xb084b0648073607270627681b490649086b960b961a5b084b06481939873a673807360727632b68176818671647197417031327086b961a581939873a6739843914390437632734170414031
private theorem box27679_14_gram248_checked : box27679_14_gram248.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram247_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram248_run (by decide +kernel)

private def box27679_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram247_right.bind (run row27679Orientation.signs 32 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873a67380736072763276818671a471647197417031b490a490327086b9a3976197a097a18761a5b08481939873a6738173a0738073914390437632734170414031))).map Grid.toRows)
private def box27679_14_gram249_run0 : Option (Grid 12) := box27679_14_gram249_run0Rows.map Grid.ofRows
private theorem box27679_14_gram249_run0_eq : (box27679_14_gram247_right.bind (run row27679Orientation.signs 32 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873a67380736072763276818671a471647197417031b490a490327086b9a3976197a097a18761a5b08481939873a6738173a0738073914390437632734170414031)) = box27679_14_gram249_run0 := by decide +kernel

private def box27679_14_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram249_run0.bind (run row27679Orientation.signs 32 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873))).map Grid.toRows)
private def box27679_14_gram249_run32 : Option (Grid 12) := box27679_14_gram249_run32Rows.map Grid.ofRows
private theorem box27679_14_gram249_run32_eq : (box27679_14_gram249_run0.bind (run row27679Orientation.signs 32 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873)) = box27679_14_gram249_run32 := by decide +kernel

private def box27679_14_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram249_run32.bind (run row27679Orientation.signs 4 0x827182b0b2608260))).map Grid.toRows)
private def box27679_14_gram249_run64 : Option (Grid 12) := box27679_14_gram249_run64Rows.map Grid.ofRows
private theorem box27679_14_gram249_run64_eq : (box27679_14_gram249_run32.bind (run row27679Orientation.signs 4 0x827182b0b2608260)) = box27679_14_gram249_run64 := by decide +kernel

private theorem box27679_14_gram249_run : box27679_14_gram247_right.bind (run row27679Orientation.signs 68 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873a67380736072763276818671a471647197417031b490a490327086b9a3976197a097a18761a5b08481939873a6738173a0738073914390437632734170414031) = box27679_14_gram249_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873a67380736072763276818671a471647197417031b490a490327086b9a3976197a097a18761a5b08481939873a6738173a0738073914390437632734170414031 box27679_14_gram249_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873 box27679_14_gram249_run32_eq (box27679_14_gram249_run64_eq))

def box27679_14_gram249 : Tree 12 := .close 68 0x827182b0b26082602160b640813080b960b96197b296b09661a5b084b064a6738073607270627632768192a0b490327086b960b984a7a39761a5b684b084a174b0648193a9739873a67380736072763276818671a471647197417031b490a490327086b9a3976197a097a18761a5b08481939873a6738173a0738073914390437632734170414031
private theorem box27679_14_gram249_checked : box27679_14_gram249.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram247_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram249_run (by decide +kernel)

def box27679_14_gram247 : Tree 12 := .split 28 0x84a7b671a471b490a4903270a0976175b08475a3a0738073763270313270a397a1976197a387a187b08381738073a8719871974173417041 3 4 (138336257421788) box27679_14_gram248 box27679_14_gram249
private theorem box27679_14_gram247_checked : box27679_14_gram247.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram246_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram247_run box27679_14_gram247_left_eq box27679_14_gram247_right_eq box27679_14_gram248_checked box27679_14_gram249_checked

private def box27679_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram246_right.bind (run row27679Orientation.signs 32 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a49092703270b5a984a7a09761a575a3a6732173a07380737632b781a97198719571a4717031a4903270a397a197a097a387a187a0878173a8719741734170417031))).map Grid.toRows)
private def box27679_14_gram250_run0 : Option (Grid 12) := box27679_14_gram250_run0Rows.map Grid.ofRows
private theorem box27679_14_gram250_run0_eq : (box27679_14_gram246_right.bind (run row27679Orientation.signs 32 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a49092703270b5a984a7a09761a575a3a6732173a07380737632b781a97198719571a4717031a4903270a397a197a097a387a187a0878173a8719741734170417031)) = box27679_14_gram250_run0 := by decide +kernel

private def box27679_14_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram250_run0.bind (run row27679Orientation.signs 32 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a490))).map Grid.toRows)
private def box27679_14_gram250_run32 : Option (Grid 12) := box27679_14_gram250_run32Rows.map Grid.ofRows
private theorem box27679_14_gram250_run32_eq : (box27679_14_gram250_run0.bind (run row27679Orientation.signs 32 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a490)) = box27679_14_gram250_run32 := by decide +kernel

private def box27679_14_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram250_run32.bind (run row27679Orientation.signs 21 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284))).map Grid.toRows)
private def box27679_14_gram250_run64 : Option (Grid 12) := box27679_14_gram250_run64Rows.map Grid.ofRows
private theorem box27679_14_gram250_run64_eq : (box27679_14_gram250_run32.bind (run row27679Orientation.signs 21 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284)) = box27679_14_gram250_run64 := by decide +kernel

private theorem box27679_14_gram250_run : box27679_14_gram246_right.bind (run row27679Orientation.signs 85 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a49092703270b5a984a7a09761a575a3a6732173a07380737632b781a97198719571a4717031a4903270a397a197a097a387a187a0878173a8719741734170417031) = box27679_14_gram250_run64 :=
  run_from_eq row27679Orientation.signs 32 53 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a49092703270b5a984a7a09761a575a3a6732173a07380737632b781a97198719571a4717031a4903270a397a197a097a387a187a0878173a8719741734170417031 box27679_14_gram250_run0_eq (run_from_eq row27679Orientation.signs 32 21 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a490 box27679_14_gram250_run32_eq (box27679_14_gram250_run64_eq))

private def box27679_14_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram250_run64 0 0 3 4 (138336257421788) false).map Grid.toRows)
private def box27679_14_gram250_left : Option (Grid 12) := box27679_14_gram250_leftRows.map Grid.ofRows
private theorem box27679_14_gram250_left_eq : splitChild? row27679Orientation.signs box27679_14_gram250_run64 0 0 3 4 (138336257421788) false = box27679_14_gram250_left := by decide +kernel

private def box27679_14_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram250_run64 0 0 3 4 (138336257421788) true).map Grid.toRows)
private def box27679_14_gram250_right : Option (Grid 12) := box27679_14_gram250_rightRows.map Grid.ofRows
private theorem box27679_14_gram250_right_eq : splitChild? row27679Orientation.signs box27679_14_gram250_run64 0 0 3 4 (138336257421788) true = box27679_14_gram250_right := by decide +kernel

private def box27679_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram250_left.bind (run row27679Orientation.signs 22 0x70627681703186b960b961a5b08481939873a6739843914390438043b07260727632b781734170414031b490))).map Grid.toRows)
private def box27679_14_gram251_run0 : Option (Grid 12) := box27679_14_gram251_run0Rows.map Grid.ofRows
private theorem box27679_14_gram251_run0_eq : (box27679_14_gram250_left.bind (run row27679Orientation.signs 22 0x70627681703186b960b961a5b08481939873a6739843914390438043b07260727632b781734170414031b490)) = box27679_14_gram251_run0 := by decide +kernel

private theorem box27679_14_gram251_run : box27679_14_gram250_left.bind (run row27679Orientation.signs 22 0x70627681703186b960b961a5b08481939873a6739843914390438043b07260727632b781734170414031b490) = box27679_14_gram251_run0 :=
  box27679_14_gram251_run0_eq

def box27679_14_gram251 : Tree 12 := .close 22 0x70627681703186b960b961a5b08481939873a6739843914390438043b07260727632b781734170414031b490
private theorem box27679_14_gram251_checked : box27679_14_gram251.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram250_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram251_run (by decide +kernel)

private def box27679_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram250_right.bind (run row27679Orientation.signs 29 0x706276b1b781b19060b9b09661a5b0726072b7817681b671703186b960b9a18761a5b184b08481939873a6739843914390438043763273414031))).map Grid.toRows)
private def box27679_14_gram252_run0 : Option (Grid 12) := box27679_14_gram252_run0Rows.map Grid.ofRows
private theorem box27679_14_gram252_run0_eq : (box27679_14_gram250_right.bind (run row27679Orientation.signs 29 0x706276b1b781b19060b9b09661a5b0726072b7817681b671703186b960b9a18761a5b184b08481939873a6739843914390438043763273414031)) = box27679_14_gram252_run0 := by decide +kernel

private theorem box27679_14_gram252_run : box27679_14_gram250_right.bind (run row27679Orientation.signs 29 0x706276b1b781b19060b9b09661a5b0726072b7817681b671703186b960b9a18761a5b184b08481939873a6739843914390438043763273414031) = box27679_14_gram252_run0 :=
  box27679_14_gram252_run0_eq

def box27679_14_gram252 : Tree 12 := .close 29 0x706276b1b781b19060b9b09661a5b0726072b7817681b671703186b960b9a18761a5b184b08481939873a6739843914390438043763273414031
private theorem box27679_14_gram252_checked : box27679_14_gram252.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram250_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram252_run (by decide +kernel)

def box27679_14_gram250 : Tree 12 := .split 85 0xb296b1a5b084b072b781b671b571b490b296b1a5b184b084b671b490b072b781b761b5a9b296b1a5b284b671b5719571b08475a3819398438043b0a2b781b2815341b4904270b5a984a7b296b1a561a5b084a174a673a27382737632b671b57195715471423192a0a49092703270b5a984a7a09761a575a3a6732173a07380737632b781a97198719571a4717031a4903270a397a197a097a387a187a0878173a8719741734170417031 3 4 (138336257421788) box27679_14_gram251 box27679_14_gram252
private theorem box27679_14_gram250_checked : box27679_14_gram250.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram246_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram250_run box27679_14_gram250_left_eq box27679_14_gram250_right_eq box27679_14_gram251_checked box27679_14_gram252_checked

def box27679_14_gram246 : Tree 12 := .split 12 0xa197a895957185719741a973817398439143904373414031 1 7 (-66836325820299) box27679_14_gram247 box27679_14_gram250
private theorem box27679_14_gram246_checked : box27679_14_gram246.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram245_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram246_run box27679_14_gram246_left_eq box27679_14_gram246_right_eq box27679_14_gram247_checked box27679_14_gram250_checked

private def box27679_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram245_right.bind (run row27679Orientation.signs 26 0xa174a490a397a097a387a187a895a973987195718571974185baa387a89575a38193984391439043a97185717341534170414031))).map Grid.toRows)
private def box27679_14_gram253_run0 : Option (Grid 12) := box27679_14_gram253_run0Rows.map Grid.ofRows
private theorem box27679_14_gram253_run0_eq : (box27679_14_gram245_right.bind (run row27679Orientation.signs 26 0xa174a490a397a097a387a187a895a973987195718571974185baa387a89575a38193984391439043a97185717341534170414031)) = box27679_14_gram253_run0 := by decide +kernel

private theorem box27679_14_gram253_run : box27679_14_gram245_right.bind (run row27679Orientation.signs 26 0xa174a490a397a097a387a187a895a973987195718571974185baa387a89575a38193984391439043a97185717341534170414031) = box27679_14_gram253_run0 :=
  box27679_14_gram253_run0_eq

private def box27679_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram253_run0 0 0 1 7 (-66836325820299) false).map Grid.toRows)
private def box27679_14_gram253_left : Option (Grid 12) := box27679_14_gram253_leftRows.map Grid.ofRows
private theorem box27679_14_gram253_left_eq : splitChild? row27679Orientation.signs box27679_14_gram253_run0 0 0 1 7 (-66836325820299) false = box27679_14_gram253_left := by decide +kernel

private def box27679_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram253_run0 0 0 1 7 (-66836325820299) true).map Grid.toRows)
private def box27679_14_gram253_right : Option (Grid 12) := box27679_14_gram253_rightRows.map Grid.ofRows
private theorem box27679_14_gram253_right_eq : splitChild? row27679Orientation.signs box27679_14_gram253_run0 0 0 1 7 (-66836325820299) true = box27679_14_gram253_right := by decide +kernel

private def box27679_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram253_left.bind (run row27679Orientation.signs 23 0x5471b49084a7b084a17475a3a471a490327084a7a397a197a097a387a187a08781738073a8719871974173417041))).map Grid.toRows)
private def box27679_14_gram254_run0 : Option (Grid 12) := box27679_14_gram254_run0Rows.map Grid.ofRows
private theorem box27679_14_gram254_run0_eq : (box27679_14_gram253_left.bind (run row27679Orientation.signs 23 0x5471b49084a7b084a17475a3a471a490327084a7a397a197a097a387a187a08781738073a8719871974173417041)) = box27679_14_gram254_run0 := by decide +kernel

private theorem box27679_14_gram254_run : box27679_14_gram253_left.bind (run row27679Orientation.signs 23 0x5471b49084a7b084a17475a3a471a490327084a7a397a197a097a387a187a08781738073a8719871974173417041) = box27679_14_gram254_run0 :=
  box27679_14_gram254_run0_eq

private def box27679_14_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram254_run0 0 0 3 4 (143035945498610) false).map Grid.toRows)
private def box27679_14_gram254_left : Option (Grid 12) := box27679_14_gram254_leftRows.map Grid.ofRows
private theorem box27679_14_gram254_left_eq : splitChild? row27679Orientation.signs box27679_14_gram254_run0 0 0 3 4 (143035945498610) false = box27679_14_gram254_left := by decide +kernel

private def box27679_14_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram254_run0 0 0 3 4 (143035945498610) true).map Grid.toRows)
private def box27679_14_gram254_right : Option (Grid 12) := box27679_14_gram254_rightRows.map Grid.ofRows
private theorem box27679_14_gram254_right_eq : splitChild? row27679Orientation.signs box27679_14_gram254_run0 0 0 3 4 (143035945498610) true = box27679_14_gram254_right := by decide +kernel

private def box27679_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram254_left.bind (run row27679Orientation.signs 32 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b960b984a76497a39761a5b08481939873a67380737632b781b671a47197417031b490a4903270a3976197a097a187a08781738073914390437632734170414031))).map Grid.toRows)
private def box27679_14_gram255_run0 : Option (Grid 12) := box27679_14_gram255_run0Rows.map Grid.ofRows
private theorem box27679_14_gram255_run0_eq : (box27679_14_gram254_left.bind (run row27679Orientation.signs 32 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b960b984a76497a39761a5b08481939873a67380737632b781b671a47197417031b490a4903270a3976197a097a187a08781738073914390437632734170414031)) = box27679_14_gram255_run0 := by decide +kernel

private def box27679_14_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram255_run0.bind (run row27679Orientation.signs 19 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b9))).map Grid.toRows)
private def box27679_14_gram255_run32 : Option (Grid 12) := box27679_14_gram255_run32Rows.map Grid.ofRows
private theorem box27679_14_gram255_run32_eq : (box27679_14_gram255_run0.bind (run row27679Orientation.signs 19 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b9)) = box27679_14_gram255_run32 := by decide +kernel

private theorem box27679_14_gram255_run : box27679_14_gram254_left.bind (run row27679Orientation.signs 51 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b960b984a76497a39761a5b08481939873a67380737632b781b671a47197417031b490a4903270a3976197a097a187a08781738073914390437632734170414031) = box27679_14_gram255_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b960b984a76497a39761a5b08481939873a67380737632b781b671a47197417031b490a4903270a3976197a097a187a08781738073914390437632734170414031 box27679_14_gram255_run0_eq (box27679_14_gram255_run32_eq)

def box27679_14_gram255 : Tree 12 := .close 51 0x706276b1b781b19060b9b09661a5b084b064a673607276327681b67186716371b490327086b960b984a76497a39761a5b08481939873a67380737632b781b671a47197417031b490a4903270a3976197a097a187a08781738073914390437632734170414031
private theorem box27679_14_gram255_checked : box27679_14_gram255.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram254_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram255_run (by decide +kernel)

private def box27679_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram254_right.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a381939873a67380737632b6719571a4715471974170315031b490a4903270a3976197a097a387a187a087b08475a3817380739143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram256_run0 : Option (Grid 12) := box27679_14_gram256_run0Rows.map Grid.ofRows
private theorem box27679_14_gram256_run0_eq : (box27679_14_gram254_right.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a381939873a67380737632b6719571a4715471974170315031b490a4903270a3976197a097a387a187a087b08475a3817380739143904376327341534170414031)) = box27679_14_gram256_run0 := by decide +kernel

private def box27679_14_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram256_run0.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a3))).map Grid.toRows)
private def box27679_14_gram256_run32 : Option (Grid 12) := box27679_14_gram256_run32Rows.map Grid.ofRows
private theorem box27679_14_gram256_run32_eq : (box27679_14_gram256_run0.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a3)) = box27679_14_gram256_run32 := by decide +kernel

private def box27679_14_gram256_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram256_run32.bind (run row27679Orientation.signs 14 0x719661a5976575a3a6739571a37163715341762060b96197b09661a5))).map Grid.toRows)
private def box27679_14_gram256_run64 : Option (Grid 12) := box27679_14_gram256_run64Rows.map Grid.ofRows
private theorem box27679_14_gram256_run64_eq : (box27679_14_gram256_run32.bind (run row27679Orientation.signs 14 0x719661a5976575a3a6739571a37163715341762060b96197b09661a5)) = box27679_14_gram256_run64 := by decide +kernel

private theorem box27679_14_gram256_run : box27679_14_gram254_right.bind (run row27679Orientation.signs 78 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a381939873a67380737632b6719571a4715471974170315031b490a4903270a3976197a097a387a187a087b08475a3817380739143904376327341534170414031) = box27679_14_gram256_run64 :=
  run_from_eq row27679Orientation.signs 32 46 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a381939873a67380737632b6719571a4715471974170315031b490a4903270a3976197a097a387a187a087b08475a3817380739143904376327341534170414031 box27679_14_gram256_run0_eq (run_from_eq row27679Orientation.signs 32 14 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a3 box27679_14_gram256_run32_eq (box27679_14_gram256_run64_eq))

def box27679_14_gram256 : Tree 12 := .close 78 0x719661a5976575a3a6739571a37163715341762060b96197b09661a57695a175b684b084b06475a3a6738073607276327681867195715471637153717051534150416431b490327086b960b984a76497a397759661a57695b08475a381939873a67380737632b6719571a4715471974170315031b490a4903270a3976197a097a387a187a087b08475a3817380739143904376327341534170414031
private theorem box27679_14_gram256_checked : box27679_14_gram256.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram254_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram256_run (by decide +kernel)

def box27679_14_gram254 : Tree 12 := .split 23 0x5471b49084a7b084a17475a3a471a490327084a7a397a197a097a387a187a08781738073a8719871974173417041 3 4 (143035945498610) box27679_14_gram255 box27679_14_gram256
private theorem box27679_14_gram254_checked : box27679_14_gram254.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram253_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram254_run box27679_14_gram254_left_eq box27679_14_gram254_right_eq box27679_14_gram255_checked box27679_14_gram256_checked

private def box27679_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram253_right.bind (run row27679Orientation.signs 32 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a4909270327084a7a09761a5a17475a3a673a0737632b781a471547153417031a4903270a397a197a097a387a187a08775a38193b083987381738073a8715471974173417041))).map Grid.toRows)
private def box27679_14_gram257_run0 : Option (Grid 12) := box27679_14_gram257_run0Rows.map Grid.ofRows
private theorem box27679_14_gram257_run0_eq : (box27679_14_gram253_right.bind (run row27679Orientation.signs 32 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a4909270327084a7a09761a5a17475a3a673a0737632b781a471547153417031a4903270a397a197a097a387a187a08775a38193b083987381738073a8715471974173417041)) = box27679_14_gram257_run0 := by decide +kernel

private def box27679_14_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram257_run0.bind (run row27679Orientation.signs 32 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a49092703270))).map Grid.toRows)
private def box27679_14_gram257_run32 : Option (Grid 12) := box27679_14_gram257_run32Rows.map Grid.ofRows
private theorem box27679_14_gram257_run32_eq : (box27679_14_gram257_run0.bind (run row27679Orientation.signs 32 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a49092703270)) = box27679_14_gram257_run32 := by decide +kernel

private def box27679_14_gram257_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram257_run32.bind (run row27679Orientation.signs 6 0xb490b0a25471b296b284b084))).map Grid.toRows)
private def box27679_14_gram257_run64 : Option (Grid 12) := box27679_14_gram257_run64Rows.map Grid.ofRows
private theorem box27679_14_gram257_run64_eq : (box27679_14_gram257_run32.bind (run row27679Orientation.signs 6 0xb490b0a25471b296b284b084)) = box27679_14_gram257_run64 := by decide +kernel

private theorem box27679_14_gram257_run : box27679_14_gram253_right.bind (run row27679Orientation.signs 70 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a4909270327084a7a09761a5a17475a3a673a0737632b781a471547153417031a4903270a397a197a097a387a187a08775a38193b083987381738073a8715471974173417041) = box27679_14_gram257_run64 :=
  run_from_eq row27679Orientation.signs 32 38 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a4909270327084a7a09761a5a17475a3a673a0737632b781a471547153417031a4903270a397a197a097a387a187a08775a38193b083987381738073a8715471974173417041 box27679_14_gram257_run0_eq (run_from_eq row27679Orientation.signs 32 6 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a49092703270 box27679_14_gram257_run32_eq (box27679_14_gram257_run64_eq))

private def box27679_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram257_run64 0 0 3 4 (143035945498610) false).map Grid.toRows)
private def box27679_14_gram257_left : Option (Grid 12) := box27679_14_gram257_leftRows.map Grid.ofRows
private theorem box27679_14_gram257_left_eq : splitChild? row27679Orientation.signs box27679_14_gram257_run64 0 0 3 4 (143035945498610) false = box27679_14_gram257_left := by decide +kernel

private def box27679_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram257_run64 0 0 3 4 (143035945498610) true).map Grid.toRows)
private def box27679_14_gram257_right : Option (Grid 12) := box27679_14_gram257_rightRows.map Grid.ofRows
private theorem box27679_14_gram257_right_eq : splitChild? row27679Orientation.signs box27679_14_gram257_run64 0 0 3 4 (143035945498610) true = box27679_14_gram257_right := by decide +kernel

private def box27679_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram257_left.bind (run row27679Orientation.signs 32 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b78176819571a471637197417031b490a490327086b9a397a097a387a187a08761a5b284b184b08475a381939873a6738273817380739143904376327341534170414031))).map Grid.toRows)
private def box27679_14_gram258_run0 : Option (Grid 12) := box27679_14_gram258_run0Rows.map Grid.ofRows
private theorem box27679_14_gram258_run0_eq : (box27679_14_gram257_left.bind (run row27679Orientation.signs 32 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b78176819571a471637197417031b490a490327086b9a397a097a387a187a08761a5b284b184b08475a381939873a6738273817380739143904376327341534170414031)) = box27679_14_gram258_run0 := by decide +kernel

private def box27679_14_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram258_run0.bind (run row27679Orientation.signs 32 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b7817681))).map Grid.toRows)
private def box27679_14_gram258_run32 : Option (Grid 12) := box27679_14_gram258_run32Rows.map Grid.ofRows
private theorem box27679_14_gram258_run32_eq : (box27679_14_gram258_run0.bind (run row27679Orientation.signs 32 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b7817681)) = box27679_14_gram258_run32 := by decide +kernel

private def box27679_14_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram258_run32.bind (run row27679Orientation.signs 18 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673))).map Grid.toRows)
private def box27679_14_gram258_run64 : Option (Grid 12) := box27679_14_gram258_run64Rows.map Grid.ofRows
private theorem box27679_14_gram258_run64_eq : (box27679_14_gram258_run32.bind (run row27679Orientation.signs 18 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673)) = box27679_14_gram258_run64 := by decide +kernel

private theorem box27679_14_gram258_run : box27679_14_gram257_left.bind (run row27679Orientation.signs 82 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b78176819571a471637197417031b490a490327086b9a397a097a387a187a08761a5b284b184b08475a381939873a6738273817380739143904376327341534170414031) = box27679_14_gram258_run64 :=
  run_from_eq row27679Orientation.signs 32 50 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b78176819571a471637197417031b490a490327086b9a397a097a387a187a08761a5b284b184b08475a381939873a6738273817380739143904376327341534170414031 box27679_14_gram258_run0_eq (run_from_eq row27679Orientation.signs 32 18 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b7817681 box27679_14_gram258_run32_eq (box27679_14_gram258_run64_eq))

def box27679_14_gram258 : Tree 12 := .close 82 0xb2818271b2618261b19061902160813080b960b96197219792a6b09661a586b4b084a673a2738073a6536072706276327681b6716471637153716431b490327086b960b984a7a3976197759661a5b184b08475a381939873a6738073b0727632b78176819571a471637197417031b490a490327086b9a397a097a387a187a08761a5b284b184b08475a381939873a6738273817380739143904376327341534170414031
private theorem box27679_14_gram258_checked : box27679_14_gram258.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram257_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram258_run (by decide +kernel)

private def box27679_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram257_right.bind (run row27679Orientation.signs 32 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a3977596529661a5b08475a381939873a67380737653504376329571a471974170315031b490a49092703270a097a387a18775a38173914390437341534170414031))).map Grid.toRows)
private def box27679_14_gram259_run0 : Option (Grid 12) := box27679_14_gram259_run0Rows.map Grid.ofRows
private theorem box27679_14_gram259_run0_eq : (box27679_14_gram257_right.bind (run row27679Orientation.signs 32 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a3977596529661a5b08475a381939873a67380737653504376329571a471974170315031b490a49092703270a097a387a18775a38173914390437341534170414031)) = box27679_14_gram259_run0 := by decide +kernel

private def box27679_14_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram259_run0.bind (run row27679Orientation.signs 32 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a397))).map Grid.toRows)
private def box27679_14_gram259_run32 : Option (Grid 12) := box27679_14_gram259_run32Rows.map Grid.ofRows
private theorem box27679_14_gram259_run32_eq : (box27679_14_gram259_run0.bind (run row27679Orientation.signs 32 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a397)) = box27679_14_gram259_run32 := by decide +kernel

private def box27679_14_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram259_run32.bind (run row27679Orientation.signs 12 0x804384b2807282b1b2818271b4904290b1909270216060b9))).map Grid.toRows)
private def box27679_14_gram259_run64 : Option (Grid 12) := box27679_14_gram259_run64Rows.map Grid.ofRows
private theorem box27679_14_gram259_run64_eq : (box27679_14_gram259_run32.bind (run row27679Orientation.signs 12 0x804384b2807282b1b2818271b4904290b1909270216060b9)) = box27679_14_gram259_run64 := by decide +kernel

private theorem box27679_14_gram259_run : box27679_14_gram257_right.bind (run row27679Orientation.signs 76 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a3977596529661a5b08475a381939873a67380737653504376329571a471974170315031b490a49092703270a097a387a18775a38173914390437341534170414031) = box27679_14_gram259_run64 :=
  run_from_eq row27679Orientation.signs 32 44 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a3977596529661a5b08475a381939873a67380737653504376329571a471974170315031b490a49092703270a097a387a18775a38173914390437341534170414031 box27679_14_gram259_run0_eq (run_from_eq row27679Orientation.signs 32 12 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a397 box27679_14_gram259_run32_eq (box27679_14_gram259_run64_eq))

def box27679_14_gram259 : Tree 12 := .close 76 0x804384b2807282b1b2818271b4904290b1909270216060b942976197219792a6b296b09661a576959265b084b06475a3a673a27352738073a6536072763276819571637153717051b4909270327086b960b984a76497a3977596529661a5b08475a381939873a67380737653504376329571a471974170315031b490a49092703270a097a387a18775a38173914390437341534170414031
private theorem box27679_14_gram259_checked : box27679_14_gram259.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram257_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram259_run (by decide +kernel)

def box27679_14_gram257 : Tree 12 := .split 70 0xb490b0a25471b296b284b08475a3b671b7815341b490423192a092703270984084a7b29661a5b184b084a673a2738273a07380737632a971b671a4715471705150415031b490a4909270327084a7a09761a5a17475a3a673a0737632b781a471547153417031a4903270a397a197a097a387a187a08775a38193b083987381738073a8715471974173417041 3 4 (143035945498610) box27679_14_gram258 box27679_14_gram259
private theorem box27679_14_gram257_checked : box27679_14_gram257.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram253_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram257_run box27679_14_gram257_left_eq box27679_14_gram257_right_eq box27679_14_gram258_checked box27679_14_gram259_checked

def box27679_14_gram253 : Tree 12 := .split 26 0xa174a490a397a097a387a187a895a973987195718571974185baa387a89575a38193984391439043a97185717341534170414031 1 7 (-66836325820299) box27679_14_gram254 box27679_14_gram257
private theorem box27679_14_gram253_checked : box27679_14_gram253.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram245_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram253_run box27679_14_gram253_left_eq box27679_14_gram253_right_eq box27679_14_gram254_checked box27679_14_gram257_checked

def box27679_14_gram245 : Tree 12 := .split 29 0x85ba75a3a387a8b4b571a471a187a8b4a4715471a187a8b475a3a471a387a187a17575a3a8b7a397a387a0877653b78198719571974173417031 3 4 (140686101460199) box27679_14_gram246 box27679_14_gram253
theorem box27679_14_gram245_checked : box27679_14_gram245.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram229_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram245_run box27679_14_gram245_left_eq box27679_14_gram245_right_eq box27679_14_gram246_checked box27679_14_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
