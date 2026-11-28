module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_6_gram129_run : box27679_6_gram73_right.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram73_right :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram73_right

private def box27679_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_right 0 0 3 4 (145955191433003) false).map Grid.toRows)
private def box27679_6_gram129_left : Option (Grid 12) := box27679_6_gram129_leftRows.map Grid.ofRows
private theorem box27679_6_gram129_left_eq : splitChild? row27679Orientation.signs box27679_6_gram73_right 0 0 3 4 (145955191433003) false = box27679_6_gram129_left := by decide +kernel

private def box27679_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram73_right 0 0 3 4 (145955191433003) true).map Grid.toRows)
private def box27679_6_gram129_right : Option (Grid 12) := box27679_6_gram129_rightRows.map Grid.ofRows
private theorem box27679_6_gram129_right_eq : splitChild? row27679Orientation.signs box27679_6_gram73_right 0 0 3 4 (145955191433003) true = box27679_6_gram129_right := by decide +kernel

private def box27679_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram129_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031))).map Grid.toRows)
private def box27679_6_gram130_run0 : Option (Grid 12) := box27679_6_gram130_run0Rows.map Grid.ofRows
private theorem box27679_6_gram130_run0_eq : (box27679_6_gram129_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031)) = box27679_6_gram130_run0 := by decide +kernel

private theorem box27679_6_gram130_run : box27679_6_gram129_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031) = box27679_6_gram130_run0 :=
  box27679_6_gram130_run0_eq

private def box27679_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram130_run0 0 0 1 7 (-40131107159234) false).map Grid.toRows)
private def box27679_6_gram130_left : Option (Grid 12) := box27679_6_gram130_leftRows.map Grid.ofRows
private theorem box27679_6_gram130_left_eq : splitChild? row27679Orientation.signs box27679_6_gram130_run0 0 0 1 7 (-40131107159234) false = box27679_6_gram130_left := by decide +kernel

private def box27679_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram130_run0 0 0 1 7 (-40131107159234) true).map Grid.toRows)
private def box27679_6_gram130_right : Option (Grid 12) := box27679_6_gram130_rightRows.map Grid.ofRows
private theorem box27679_6_gram130_right_eq : splitChild? row27679Orientation.signs box27679_6_gram130_run0 0 0 1 7 (-40131107159234) true = box27679_6_gram130_right := by decide +kernel

private theorem box27679_6_gram131_run : box27679_6_gram130_left.bind (run row27679Orientation.signs 0 0x0) = box27679_6_gram130_left :=
  run_from_zero row27679Orientation.signs 0 box27679_6_gram130_left

private def box27679_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram130_left 0 0 3 4 (135885400923996) false).map Grid.toRows)
private def box27679_6_gram131_left : Option (Grid 12) := box27679_6_gram131_leftRows.map Grid.ofRows
private theorem box27679_6_gram131_left_eq : splitChild? row27679Orientation.signs box27679_6_gram130_left 0 0 3 4 (135885400923996) false = box27679_6_gram131_left := by decide +kernel

private def box27679_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram130_left 0 0 3 4 (135885400923996) true).map Grid.toRows)
private def box27679_6_gram131_right : Option (Grid 12) := box27679_6_gram131_rightRows.map Grid.ofRows
private theorem box27679_6_gram131_right_eq : splitChild? row27679Orientation.signs box27679_6_gram130_left 0 0 3 4 (135885400923996) true = box27679_6_gram131_right := by decide +kernel

private def box27679_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram131_left.bind (run row27679Orientation.signs 11 0xa490a0516043a0915091609498439143904364314031))).map Grid.toRows)
private def box27679_6_gram132_run0 : Option (Grid 12) := box27679_6_gram132_run0Rows.map Grid.ofRows
private theorem box27679_6_gram132_run0_eq : (box27679_6_gram131_left.bind (run row27679Orientation.signs 11 0xa490a0516043a0915091609498439143904364314031)) = box27679_6_gram132_run0 := by decide +kernel

private theorem box27679_6_gram132_run : box27679_6_gram131_left.bind (run row27679Orientation.signs 11 0xa490a0516043a0915091609498439143904364314031) = box27679_6_gram132_run0 :=
  box27679_6_gram132_run0_eq

private def box27679_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram132_run0 0 0 1 7 (-50164606695862) false).map Grid.toRows)
private def box27679_6_gram132_left : Option (Grid 12) := box27679_6_gram132_leftRows.map Grid.ofRows
private theorem box27679_6_gram132_left_eq : splitChild? row27679Orientation.signs box27679_6_gram132_run0 0 0 1 7 (-50164606695862) false = box27679_6_gram132_left := by decide +kernel

private def box27679_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram132_run0 0 0 1 7 (-50164606695862) true).map Grid.toRows)
private def box27679_6_gram132_right : Option (Grid 12) := box27679_6_gram132_rightRows.map Grid.ofRows
private theorem box27679_6_gram132_right_eq : splitChild? row27679Orientation.signs box27679_6_gram132_run0 0 0 1 7 (-50164606695862) true = box27679_6_gram132_right := by decide +kernel

private def box27679_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram132_left.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b78195718571a4715471a371a05185ba6197b1a5a17575a3504386727632b5715471a37132707620a17575a3a973a0917031a397a387a187807370919871974173417041))).map Grid.toRows)
private def box27679_6_gram133_run0 : Option (Grid 12) := box27679_6_gram133_run0Rows.map Grid.ofRows
private theorem box27679_6_gram133_run0_eq : (box27679_6_gram132_left.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b78195718571a4715471a371a05185ba6197b1a5a17575a3504386727632b5715471a37132707620a17575a3a973a0917031a397a387a187807370919871974173417041)) = box27679_6_gram133_run0 := by decide +kernel

private def box27679_6_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram133_run0.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b7819571))).map Grid.toRows)
private def box27679_6_gram133_run32 : Option (Grid 12) := box27679_6_gram133_run32Rows.map Grid.ofRows
private theorem box27679_6_gram133_run32_eq : (box27679_6_gram133_run0.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b7819571)) = box27679_6_gram133_run32 := by decide +kernel

private def box27679_6_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram133_run32.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a1756175))).map Grid.toRows)
private def box27679_6_gram133_run64 : Option (Grid 12) := box27679_6_gram133_run64Rows.map Grid.ofRows
private theorem box27679_6_gram133_run64_eq : (box27679_6_gram133_run32.bind (run row27679Orientation.signs 32 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a1756175)) = box27679_6_gram133_run64 := by decide +kernel

private def box27679_6_gram133_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram133_run64.bind (run row27679Orientation.signs 11 0x6430631060a9a087a096648561758043607270627681))).map Grid.toRows)
private def box27679_6_gram133_run96 : Option (Grid 12) := box27679_6_gram133_run96Rows.map Grid.ofRows
private theorem box27679_6_gram133_run96_eq : (box27679_6_gram133_run64.bind (run row27679Orientation.signs 11 0x6430631060a9a087a096648561758043607270627681)) = box27679_6_gram133_run96 := by decide +kernel

private theorem box27679_6_gram133_run : box27679_6_gram132_left.bind (run row27679Orientation.signs 107 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b78195718571a4715471a371a05185ba6197b1a5a17575a3504386727632b5715471a37132707620a17575a3a973a0917031a397a387a187807370919871974173417041) = box27679_6_gram133_run96 :=
  run_from_eq row27679Orientation.signs 32 75 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b78195718571a4715471a371a05185ba6197b1a5a17575a3504386727632b5715471a37132707620a17575a3a973a0917031a397a387a187807370919871974173417041 box27679_6_gram133_run0_eq (run_from_eq row27679Orientation.signs 32 43 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b7819571 box27679_6_gram133_run32_eq (run_from_eq row27679Orientation.signs 32 11 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a1756175 box27679_6_gram133_run64_eq (box27679_6_gram133_run96_eq)))

def box27679_6_gram133 : Tree 12 := .close 107 0x6430631060a9a087a09664856175804360727062768175815481a9718671857185ba86b960a984a7a187a08761858193867398538653984380437632a871b67186718571a4903270984085ba86b984a7a087a175617575a3a6538043b781a971a871b671b571a371a05170515031a490984084a7a387a187b1a5a17575a3a091a0515341a490a8b7a387a187a895a17575a3b78195718571a4715471a371a05185ba6197b1a5a17575a3504386727632b5715471a37132707620a17575a3a973a0917031a397a387a187807370919871974173417041
private theorem box27679_6_gram133_checked : box27679_6_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram133_run (by decide +kernel)

private def box27679_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram132_right.bind (run row27679Orientation.signs 32 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632a091a971b571a4715031a49032706197a097a387a187a395b193807375a1a091a971a871534170317620a8b7a397a1877094a174b78195715471974173417041))).map Grid.toRows)
private def box27679_6_gram134_run0 : Option (Grid 12) := box27679_6_gram134_run0Rows.map Grid.ofRows
private theorem box27679_6_gram134_run0_eq : (box27679_6_gram132_right.bind (run row27679Orientation.signs 32 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632a091a971b571a4715031a49032706197a097a387a187a395b193807375a1a091a971a871534170317620a8b7a397a1877094a174b78195715471974173417041)) = box27679_6_gram134_run0 := by decide +kernel

private def box27679_6_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram134_run0.bind (run row27679Orientation.signs 19 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632))).map Grid.toRows)
private def box27679_6_gram134_run32 : Option (Grid 12) := box27679_6_gram134_run32Rows.map Grid.ofRows
private theorem box27679_6_gram134_run32_eq : (box27679_6_gram134_run0.bind (run row27679Orientation.signs 19 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632)) = box27679_6_gram134_run32 := by decide +kernel

private theorem box27679_6_gram134_run : box27679_6_gram132_right.bind (run row27679Orientation.signs 51 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632a091a971b571a4715031a49032706197a097a387a187a395b193807375a1a091a971a871534170317620a8b7a397a1877094a174b78195715471974173417041) = box27679_6_gram134_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632a091a971b571a4715031a49032706197a097a387a187a395b193807375a1a091a971a871534170317620a8b7a397a1877094a174b78195715471974173417041 box27679_6_gram134_run0_eq (box27679_6_gram134_run32_eq)

def box27679_6_gram134 : Tree 12 := .close 51 0xb096b084b06480436072b671647160a984a7b1a5a095a1756175b08476a395a375a3a6537632a091a971b571a4715031a49032706197a097a387a187a395b193807375a1a091a971a871534170317620a8b7a397a1877094a174b78195715471974173417041
private theorem box27679_6_gram134_checked : box27679_6_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram134_run (by decide +kernel)

def box27679_6_gram132 : Tree 12 := .split 11 0xa490a0516043a0915091609498439143904364314031 1 7 (-50164606695862) box27679_6_gram133 box27679_6_gram134
private theorem box27679_6_gram132_checked : box27679_6_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram131_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram132_run box27679_6_gram132_left_eq box27679_6_gram132_right_eq box27679_6_gram133_checked box27679_6_gram134_checked

private def box27679_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram131_right.bind (run row27679Orientation.signs 10 0xa490a074b1935491a09170319143904373414031))).map Grid.toRows)
private def box27679_6_gram135_run0 : Option (Grid 12) := box27679_6_gram135_run0Rows.map Grid.ofRows
private theorem box27679_6_gram135_run0_eq : (box27679_6_gram131_right.bind (run row27679Orientation.signs 10 0xa490a074b1935491a09170319143904373414031)) = box27679_6_gram135_run0 := by decide +kernel

private theorem box27679_6_gram135_run : box27679_6_gram131_right.bind (run row27679Orientation.signs 10 0xa490a074b1935491a09170319143904373414031) = box27679_6_gram135_run0 :=
  box27679_6_gram135_run0_eq

private def box27679_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram135_run0 0 0 1 7 (-50164606695862) false).map Grid.toRows)
private def box27679_6_gram135_left : Option (Grid 12) := box27679_6_gram135_leftRows.map Grid.ofRows
private theorem box27679_6_gram135_left_eq : splitChild? row27679Orientation.signs box27679_6_gram135_run0 0 0 1 7 (-50164606695862) false = box27679_6_gram135_left := by decide +kernel

private def box27679_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram135_run0 0 0 1 7 (-50164606695862) true).map Grid.toRows)
private def box27679_6_gram135_right : Option (Grid 12) := box27679_6_gram135_rightRows.map Grid.ofRows
private theorem box27679_6_gram135_right_eq : splitChild? row27679Orientation.signs box27679_6_gram135_run0 0 0 1 7 (-50164606695862) true = box27679_6_gram135_right := by decide +kernel

private def box27679_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram135_left.bind (run row27679Orientation.signs 32 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031a49085baa387a187a6737563a8715341a8b7a17575a3b7815471a3716497b1a5a17575637632b5713270a07475a3534170417031a397a3877653547197417341))).map Grid.toRows)
private def box27679_6_gram136_run0 : Option (Grid 12) := box27679_6_gram136_run0Rows.map Grid.ofRows
private theorem box27679_6_gram136_run0_eq : (box27679_6_gram135_left.bind (run row27679Orientation.signs 32 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031a49085baa387a187a6737563a8715341a8b7a17575a3b7815471a3716497b1a5a17575637632b5713270a07475a3534170417031a397a3877653547197417341)) = box27679_6_gram136_run0 := by decide +kernel

private def box27679_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram136_run0.bind (run row27679Orientation.signs 19 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031))).map Grid.toRows)
private def box27679_6_gram136_run32 : Option (Grid 12) := box27679_6_gram136_run32Rows.map Grid.ofRows
private theorem box27679_6_gram136_run32_eq : (box27679_6_gram136_run0.bind (run row27679Orientation.signs 19 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031)) = box27679_6_gram136_run32 := by decide +kernel

private theorem box27679_6_gram136_run : box27679_6_gram135_left.bind (run row27679Orientation.signs 51 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031a49085baa387a187a6737563a8715341a8b7a17575a3b7815471a3716497b1a5a17575637632b5713270a07475a3534170417031a397a3877653547197417341) = box27679_6_gram136_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031a49085baa387a187a6737563a8715341a8b7a17575a3b7815471a3716497b1a5a17575637632b5713270a07475a3534170417031a397a3877653547197417341 box27679_6_gram136_run0_eq (box27679_6_gram136_run32_eq)

def box27679_6_gram136 : Tree 12 := .close 51 0xa17575a37563763232a0a340a096a6536072a0515341504176536043a0917581a97154715031a49085baa387a187a6737563a8715341a8b7a17575a3b7815471a3716497b1a5a17575637632b5713270a07475a3534170417031a397a3877653547197417341
private theorem box27679_6_gram136_checked : box27679_6_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram135_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram136_run (by decide +kernel)

private def box27679_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram135_right.bind (run row27679Orientation.signs 32 0x70627681603161a5a175a6736173865376328571327085ba86b9a187a39575a3b593b6737632b781a971a871b54153417041703132709840a8b7a397a387a1877094b384b174a1747653b78198719571547197417341))).map Grid.toRows)
private def box27679_6_gram137_run0 : Option (Grid 12) := box27679_6_gram137_run0Rows.map Grid.ofRows
private theorem box27679_6_gram137_run0_eq : (box27679_6_gram135_right.bind (run row27679Orientation.signs 32 0x70627681603161a5a175a6736173865376328571327085ba86b9a187a39575a3b593b6737632b781a971a871b54153417041703132709840a8b7a397a387a1877094b384b174a1747653b78198719571547197417341)) = box27679_6_gram137_run0 := by decide +kernel

private def box27679_6_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram137_run0.bind (run row27679Orientation.signs 11 0x70627681603161a5a175a67361738653763285713270))).map Grid.toRows)
private def box27679_6_gram137_run32 : Option (Grid 12) := box27679_6_gram137_run32Rows.map Grid.ofRows
private theorem box27679_6_gram137_run32_eq : (box27679_6_gram137_run0.bind (run row27679Orientation.signs 11 0x70627681603161a5a175a67361738653763285713270)) = box27679_6_gram137_run32 := by decide +kernel

private theorem box27679_6_gram137_run : box27679_6_gram135_right.bind (run row27679Orientation.signs 43 0x70627681603161a5a175a6736173865376328571327085ba86b9a187a39575a3b593b6737632b781a971a871b54153417041703132709840a8b7a397a387a1877094b384b174a1747653b78198719571547197417341) = box27679_6_gram137_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x70627681603161a5a175a6736173865376328571327085ba86b9a187a39575a3b593b6737632b781a971a871b54153417041703132709840a8b7a397a387a1877094b384b174a1747653b78198719571547197417341 box27679_6_gram137_run0_eq (box27679_6_gram137_run32_eq)

def box27679_6_gram137 : Tree 12 := .close 43 0x70627681603161a5a175a6736173865376328571327085ba86b9a187a39575a3b593b6737632b781a971a871b54153417041703132709840a8b7a397a387a1877094b384b174a1747653b78198719571547197417341
private theorem box27679_6_gram137_checked : box27679_6_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram135_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram137_run (by decide +kernel)

def box27679_6_gram135 : Tree 12 := .split 10 0xa490a074b1935491a09170319143904373414031 1 7 (-50164606695862) box27679_6_gram136 box27679_6_gram137
private theorem box27679_6_gram135_checked : box27679_6_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram131_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram135_run box27679_6_gram135_left_eq box27679_6_gram135_right_eq box27679_6_gram136_checked box27679_6_gram137_checked

def box27679_6_gram131 : Tree 12 := .split 0 0x0 3 4 (135885400923996) box27679_6_gram132 box27679_6_gram135
private theorem box27679_6_gram131_checked : box27679_6_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram131_run box27679_6_gram131_left_eq box27679_6_gram131_right_eq box27679_6_gram132_checked box27679_6_gram135_checked

private def box27679_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram130_right.bind (run row27679Orientation.signs 32 0xa074a0634063a65360727062a051a341504170317385a17576536043758154818571a471503185baa3b8a8b7a187b593b573645375a1b7815341a8b7a187a8b4b384b174a174b7819571a4718471547197417341))).map Grid.toRows)
private def box27679_6_gram138_run0 : Option (Grid 12) := box27679_6_gram138_run0Rows.map Grid.ofRows
private theorem box27679_6_gram138_run0_eq : (box27679_6_gram130_right.bind (run row27679Orientation.signs 32 0xa074a0634063a65360727062a051a341504170317385a17576536043758154818571a471503185baa3b8a8b7a187b593b573645375a1b7815341a8b7a187a8b4b384b174a174b7819571a4718471547197417341)) = box27679_6_gram138_run0 := by decide +kernel

private def box27679_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram138_run0.bind (run row27679Orientation.signs 10 0xa074a0634063a65360727062a051a34150417031))).map Grid.toRows)
private def box27679_6_gram138_run32 : Option (Grid 12) := box27679_6_gram138_run32Rows.map Grid.ofRows
private theorem box27679_6_gram138_run32_eq : (box27679_6_gram138_run0.bind (run row27679Orientation.signs 10 0xa074a0634063a65360727062a051a34150417031)) = box27679_6_gram138_run32 := by decide +kernel

private theorem box27679_6_gram138_run : box27679_6_gram130_right.bind (run row27679Orientation.signs 42 0xa074a0634063a65360727062a051a341504170317385a17576536043758154818571a471503185baa3b8a8b7a187b593b573645375a1b7815341a8b7a187a8b4b384b174a174b7819571a4718471547197417341) = box27679_6_gram138_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0xa074a0634063a65360727062a051a341504170317385a17576536043758154818571a471503185baa3b8a8b7a187b593b573645375a1b7815341a8b7a187a8b4b384b174a174b7819571a4718471547197417341 box27679_6_gram138_run0_eq (box27679_6_gram138_run32_eq)

def box27679_6_gram138 : Tree 12 := .close 42 0xa074a0634063a65360727062a051a341504170317385a17576536043758154818571a471503185baa3b8a8b7a187b593b573645375a1b7815341a8b7a187a8b4b384b174a174b7819571a4718471547197417341
private theorem box27679_6_gram138_checked : box27679_6_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram130_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram138_run (by decide +kernel)

def box27679_6_gram130 : Tree 12 := .split 7 0xa187a8b7b781b741b19391434031 1 7 (-40131107159234) box27679_6_gram131 box27679_6_gram138
private theorem box27679_6_gram130_checked : box27679_6_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram129_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram130_run box27679_6_gram130_left_eq box27679_6_gram130_right_eq box27679_6_gram131_checked box27679_6_gram138_checked

private def box27679_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram129_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_6_gram139_run0 : Option (Grid 12) := box27679_6_gram139_run0Rows.map Grid.ofRows
private theorem box27679_6_gram139_run0_eq : (box27679_6_gram129_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_6_gram139_run0 := by decide +kernel

private theorem box27679_6_gram139_run : box27679_6_gram129_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_6_gram139_run0 :=
  box27679_6_gram139_run0_eq

private def box27679_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram139_run0 0 0 1 7 (-40131107159234) false).map Grid.toRows)
private def box27679_6_gram139_left : Option (Grid 12) := box27679_6_gram139_leftRows.map Grid.ofRows
private theorem box27679_6_gram139_left_eq : splitChild? row27679Orientation.signs box27679_6_gram139_run0 0 0 1 7 (-40131107159234) false = box27679_6_gram139_left := by decide +kernel

private def box27679_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram139_run0 0 0 1 7 (-40131107159234) true).map Grid.toRows)
private def box27679_6_gram139_right : Option (Grid 12) := box27679_6_gram139_rightRows.map Grid.ofRows
private theorem box27679_6_gram139_right_eq : splitChild? row27679Orientation.signs box27679_6_gram139_run0 0 0 1 7 (-40131107159234) true = box27679_6_gram139_right := by decide +kernel

private def box27679_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram139_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341))).map Grid.toRows)
private def box27679_6_gram140_run0 : Option (Grid 12) := box27679_6_gram140_run0Rows.map Grid.ofRows
private theorem box27679_6_gram140_run0_eq : (box27679_6_gram139_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341)) = box27679_6_gram140_run0 := by decide +kernel

private theorem box27679_6_gram140_run : box27679_6_gram139_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341) = box27679_6_gram140_run0 :=
  box27679_6_gram140_run0_eq

private def box27679_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram140_run0 0 0 3 4 (156024981942009) false).map Grid.toRows)
private def box27679_6_gram140_left : Option (Grid 12) := box27679_6_gram140_leftRows.map Grid.ofRows
private theorem box27679_6_gram140_left_eq : splitChild? row27679Orientation.signs box27679_6_gram140_run0 0 0 3 4 (156024981942009) false = box27679_6_gram140_left := by decide +kernel

private def box27679_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram140_run0 0 0 3 4 (156024981942009) true).map Grid.toRows)
private def box27679_6_gram140_right : Option (Grid 12) := box27679_6_gram140_rightRows.map Grid.ofRows
private theorem box27679_6_gram140_right_eq : splitChild? row27679Orientation.signs box27679_6_gram140_run0 0 0 3 4 (156024981942009) true = box27679_6_gram140_right := by decide +kernel

private def box27679_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram140_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box27679_6_gram141_run0 : Option (Grid 12) := box27679_6_gram141_run0Rows.map Grid.ofRows
private theorem box27679_6_gram141_run0_eq : (box27679_6_gram140_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_6_gram141_run0 := by decide +kernel

private theorem box27679_6_gram141_run : box27679_6_gram140_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_6_gram141_run0 :=
  box27679_6_gram141_run0_eq

private def box27679_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram141_run0 0 0 1 7 (-50164606695862) false).map Grid.toRows)
private def box27679_6_gram141_left : Option (Grid 12) := box27679_6_gram141_leftRows.map Grid.ofRows
private theorem box27679_6_gram141_left_eq : splitChild? row27679Orientation.signs box27679_6_gram141_run0 0 0 1 7 (-50164606695862) false = box27679_6_gram141_left := by decide +kernel

private def box27679_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram141_run0 0 0 1 7 (-50164606695862) true).map Grid.toRows)
private def box27679_6_gram141_right : Option (Grid 12) := box27679_6_gram141_rightRows.map Grid.ofRows
private theorem box27679_6_gram141_right_eq : splitChild? row27679Orientation.signs box27679_6_gram141_run0 0 0 1 7 (-50164606695862) true = box27679_6_gram141_right := by decide +kernel

private def box27679_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram141_left.bind (run row27679Orientation.signs 26 0x769176819761863186ba81a761a5a17575a3a673a653a871a371a17575a37563763253413270a397a387a1875471974173417041))).map Grid.toRows)
private def box27679_6_gram142_run0 : Option (Grid 12) := box27679_6_gram142_run0Rows.map Grid.ofRows
private theorem box27679_6_gram142_run0_eq : (box27679_6_gram141_left.bind (run row27679Orientation.signs 26 0x769176819761863186ba81a761a5a17575a3a673a653a871a371a17575a37563763253413270a397a387a1875471974173417041)) = box27679_6_gram142_run0 := by decide +kernel

private theorem box27679_6_gram142_run : box27679_6_gram141_left.bind (run row27679Orientation.signs 26 0x769176819761863186ba81a761a5a17575a3a673a653a871a371a17575a37563763253413270a397a387a1875471974173417041) = box27679_6_gram142_run0 :=
  box27679_6_gram142_run0_eq

def box27679_6_gram142 : Tree 12 := .close 26 0x769176819761863186ba81a761a5a17575a3a673a653a871a371a17575a37563763253413270a397a387a1875471974173417041
private theorem box27679_6_gram142_checked : box27679_6_gram142.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram141_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram142_run (by decide +kernel)

private def box27679_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram141_right.bind (run row27679Orientation.signs 13 0x71a5a1757563763253413270a187a8b4a4715471734170417031))).map Grid.toRows)
private def box27679_6_gram143_run0 : Option (Grid 12) := box27679_6_gram143_run0Rows.map Grid.ofRows
private theorem box27679_6_gram143_run0_eq : (box27679_6_gram141_right.bind (run row27679Orientation.signs 13 0x71a5a1757563763253413270a187a8b4a4715471734170417031)) = box27679_6_gram143_run0 := by decide +kernel

private theorem box27679_6_gram143_run : box27679_6_gram141_right.bind (run row27679Orientation.signs 13 0x71a5a1757563763253413270a187a8b4a4715471734170417031) = box27679_6_gram143_run0 :=
  box27679_6_gram143_run0_eq

def box27679_6_gram143 : Tree 12 := .close 13 0x71a5a1757563763253413270a187a8b4a4715471734170417031
private theorem box27679_6_gram143_checked : box27679_6_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram141_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram143_run (by decide +kernel)

def box27679_6_gram141 : Tree 12 := .split 2 0x91434031 1 7 (-50164606695862) box27679_6_gram142 box27679_6_gram143
private theorem box27679_6_gram141_checked : box27679_6_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram140_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram141_run box27679_6_gram141_left_eq box27679_6_gram141_right_eq box27679_6_gram142_checked box27679_6_gram143_checked

private def box27679_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram140_right.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a17521737563763221303210217321303210a187217321303210a8b72173b781534132702130a3977094b184b193819354919741327091407094b384984391439043734170414031))).map Grid.toRows)
private def box27679_6_gram144_run0 : Option (Grid 12) := box27679_6_gram144_run0Rows.map Grid.ofRows
private theorem box27679_6_gram144_run0_eq : (box27679_6_gram140_right.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a17521737563763221303210217321303210a187217321303210a8b72173b781534132702130a3977094b184b193819354919741327091407094b384984391439043734170414031)) = box27679_6_gram144_run0 := by decide +kernel

private def box27679_6_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram144_run0.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a175217375637632))).map Grid.toRows)
private def box27679_6_gram144_run32 : Option (Grid 12) := box27679_6_gram144_run32Rows.map Grid.ofRows
private theorem box27679_6_gram144_run32_eq : (box27679_6_gram144_run0.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a175217375637632)) = box27679_6_gram144_run32 := by decide +kernel

private def box27679_6_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram144_run32.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a3415341))).map Grid.toRows)
private def box27679_6_gram144_run64 : Option (Grid 12) := box27679_6_gram144_run64Rows.map Grid.ofRows
private theorem box27679_6_gram144_run64_eq : (box27679_6_gram144_run32.bind (run row27679Orientation.signs 32 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a3415341)) = box27679_6_gram144_run64 := by decide +kernel

private def box27679_6_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram144_run64.bind (run row27679Orientation.signs 12 0x85baa3b8a18761a5a365a673217376325481a87154715341))).map Grid.toRows)
private def box27679_6_gram144_run96 : Option (Grid 12) := box27679_6_gram144_run96Rows.map Grid.ofRows
private theorem box27679_6_gram144_run96_eq : (box27679_6_gram144_run64.bind (run row27679Orientation.signs 12 0x85baa3b8a18761a5a365a673217376325481a87154715341)) = box27679_6_gram144_run96 := by decide +kernel

private theorem box27679_6_gram144_run : box27679_6_gram140_right.bind (run row27679Orientation.signs 108 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a17521737563763221303210217321303210a187217321303210a8b72173b781534132702130a3977094b184b193819354919741327091407094b384984391439043734170414031) = box27679_6_gram144_run96 :=
  run_from_eq row27679Orientation.signs 32 76 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a17521737563763221303210217321303210a187217321303210a8b72173b781534132702130a3977094b184b193819354919741327091407094b384984391439043734170414031 box27679_6_gram144_run0_eq (run_from_eq row27679Orientation.signs 32 44 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a175217375637632 box27679_6_gram144_run32_eq (run_from_eq row27679Orientation.signs 32 12 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a3415341 box27679_6_gram144_run64_eq (box27679_6_gram144_run96_eq)))

private def box27679_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram144_run96 0 0 1 7 (-50164606695862) false).map Grid.toRows)
private def box27679_6_gram144_left : Option (Grid 12) := box27679_6_gram144_leftRows.map Grid.ofRows
private theorem box27679_6_gram144_left_eq : splitChild? row27679Orientation.signs box27679_6_gram144_run96 0 0 1 7 (-50164606695862) false = box27679_6_gram144_left := by decide +kernel

private def box27679_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram144_run96 0 0 1 7 (-50164606695862) true).map Grid.toRows)
private def box27679_6_gram144_right : Option (Grid 12) := box27679_6_gram144_rightRows.map Grid.ofRows
private theorem box27679_6_gram144_right_eq : splitChild? row27679Orientation.signs box27679_6_gram144_run96 0 0 1 7 (-50164606695862) true = box27679_6_gram144_right := by decide +kernel

private def box27679_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram144_left.bind (run row27679Orientation.signs 9 0xa18771a5a17575a375637632734153413210))).map Grid.toRows)
private def box27679_6_gram145_run0 : Option (Grid 12) := box27679_6_gram145_run0Rows.map Grid.ofRows
private theorem box27679_6_gram145_run0_eq : (box27679_6_gram144_left.bind (run row27679Orientation.signs 9 0xa18771a5a17575a375637632734153413210)) = box27679_6_gram145_run0 := by decide +kernel

private theorem box27679_6_gram145_run : box27679_6_gram144_left.bind (run row27679Orientation.signs 9 0xa18771a5a17575a375637632734153413210) = box27679_6_gram145_run0 :=
  box27679_6_gram145_run0_eq

def box27679_6_gram145 : Tree 12 := .close 9 0xa18771a5a17575a375637632734153413210
private theorem box27679_6_gram145_checked : box27679_6_gram145.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram144_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram145_run (by decide +kernel)

private def box27679_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram144_right.bind (run row27679Orientation.signs 7 0xa175756375818571637173415341))).map Grid.toRows)
private def box27679_6_gram146_run0 : Option (Grid 12) := box27679_6_gram146_run0Rows.map Grid.ofRows
private theorem box27679_6_gram146_run0_eq : (box27679_6_gram144_right.bind (run row27679Orientation.signs 7 0xa175756375818571637173415341)) = box27679_6_gram146_run0 := by decide +kernel

private theorem box27679_6_gram146_run : box27679_6_gram144_right.bind (run row27679Orientation.signs 7 0xa175756375818571637173415341) = box27679_6_gram146_run0 :=
  box27679_6_gram146_run0_eq

def box27679_6_gram146 : Tree 12 := .close 7 0xa175756375818571637173415341
private theorem box27679_6_gram146_checked : box27679_6_gram146.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram144_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram146_run (by decide +kernel)

def box27679_6_gram144 : Tree 12 := .split 108 0x85baa3b8a18761a5a365a673217376325481a871547153412130321085baa3b8a8b7a175a36575a3a673217375637632b7815471a341534121303210b1a5a175a36575a3a673217375637632b571a4715471a371a341534121303210a17575a321737563763275a15471a341534121303210a175217375637632a4715471534121303210217375637632547121303210a17521737563763221303210217321303210a187217321303210a8b72173b781534132702130a3977094b184b193819354919741327091407094b384984391439043734170414031 1 7 (-50164606695862) box27679_6_gram145 box27679_6_gram146
private theorem box27679_6_gram144_checked : box27679_6_gram144.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram144_run box27679_6_gram144_left_eq box27679_6_gram144_right_eq box27679_6_gram145_checked box27679_6_gram146_checked

def box27679_6_gram140 : Tree 12 := .split 6 0x76537031a187547197417341 3 4 (156024981942009) box27679_6_gram141 box27679_6_gram144
private theorem box27679_6_gram140_checked : box27679_6_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram140_run box27679_6_gram140_left_eq box27679_6_gram140_right_eq box27679_6_gram141_checked box27679_6_gram144_checked

private def box27679_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram139_right.bind (run row27679Orientation.signs 29 0x76537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731))).map Grid.toRows)
private def box27679_6_gram147_run0 : Option (Grid 12) := box27679_6_gram147_run0Rows.map Grid.ofRows
private theorem box27679_6_gram147_run0_eq : (box27679_6_gram139_right.bind (run row27679Orientation.signs 29 0x76537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731)) = box27679_6_gram147_run0 := by decide +kernel

private theorem box27679_6_gram147_run : box27679_6_gram139_right.bind (run row27679Orientation.signs 29 0x76537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731) = box27679_6_gram147_run0 :=
  box27679_6_gram147_run0_eq

def box27679_6_gram147 : Tree 12 := .close 29 0x76537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731
private theorem box27679_6_gram147_checked : box27679_6_gram147.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram147_run (by decide +kernel)

def box27679_6_gram139 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-40131107159234) box27679_6_gram140 box27679_6_gram147
private theorem box27679_6_gram139_checked : box27679_6_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram139_run box27679_6_gram139_left_eq box27679_6_gram139_right_eq box27679_6_gram140_checked box27679_6_gram147_checked

def box27679_6_gram129 : Tree 12 := .split 0 0x0 3 4 (145955191433003) box27679_6_gram130 box27679_6_gram139
theorem box27679_6_gram129_checked : box27679_6_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram129_run box27679_6_gram129_left_eq box27679_6_gram129_right_eq box27679_6_gram130_checked box27679_6_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
