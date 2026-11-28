module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram161_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_8_gram162_run0 : Option (Grid 12) := box27679_8_gram162_run0Rows.map Grid.ofRows
private theorem box27679_8_gram162_run0_eq : (box27679_8_gram161_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_8_gram162_run0 := by decide +kernel

private theorem box27679_8_gram162_run : box27679_8_gram161_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_8_gram162_run0 :=
  box27679_8_gram162_run0_eq

private def box27679_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram162_run0 0 0 1 7 (-41559269143757) false).map Grid.toRows)
private def box27679_8_gram162_left : Option (Grid 12) := box27679_8_gram162_leftRows.map Grid.ofRows
private theorem box27679_8_gram162_left_eq : splitChild? row27679Orientation.signs box27679_8_gram162_run0 0 0 1 7 (-41559269143757) false = box27679_8_gram162_left := by decide +kernel

private def box27679_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram162_run0 0 0 1 7 (-41559269143757) true).map Grid.toRows)
private def box27679_8_gram162_right : Option (Grid 12) := box27679_8_gram162_rightRows.map Grid.ofRows
private theorem box27679_8_gram162_right_eq : splitChild? row27679Orientation.signs box27679_8_gram162_run0 0 0 1 7 (-41559269143757) true = box27679_8_gram162_right := by decide +kernel

private theorem box27679_8_gram163_run : box27679_8_gram162_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram162_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram162_left

private def box27679_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram162_left 0 0 3 4 (136965019073446) false).map Grid.toRows)
private def box27679_8_gram163_left : Option (Grid 12) := box27679_8_gram163_leftRows.map Grid.ofRows
private theorem box27679_8_gram163_left_eq : splitChild? row27679Orientation.signs box27679_8_gram162_left 0 0 3 4 (136965019073446) false = box27679_8_gram163_left := by decide +kernel

private def box27679_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram162_left 0 0 3 4 (136965019073446) true).map Grid.toRows)
private def box27679_8_gram163_right : Option (Grid 12) := box27679_8_gram163_rightRows.map Grid.ofRows
private theorem box27679_8_gram163_right_eq : splitChild? row27679Orientation.signs box27679_8_gram162_left 0 0 3 4 (136965019073446) true = box27679_8_gram163_right := by decide +kernel

private def box27679_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram163_left.bind (run row27679Orientation.signs 3 0x914390434031))).map Grid.toRows)
private def box27679_8_gram164_run0 : Option (Grid 12) := box27679_8_gram164_run0Rows.map Grid.ofRows
private theorem box27679_8_gram164_run0_eq : (box27679_8_gram163_left.bind (run row27679Orientation.signs 3 0x914390434031)) = box27679_8_gram164_run0 := by decide +kernel

private theorem box27679_8_gram164_run : box27679_8_gram163_left.bind (run row27679Orientation.signs 3 0x914390434031) = box27679_8_gram164_run0 :=
  box27679_8_gram164_run0_eq

private def box27679_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram164_run0 0 0 1 7 (-51223386516590) false).map Grid.toRows)
private def box27679_8_gram164_left : Option (Grid 12) := box27679_8_gram164_leftRows.map Grid.ofRows
private theorem box27679_8_gram164_left_eq : splitChild? row27679Orientation.signs box27679_8_gram164_run0 0 0 1 7 (-51223386516590) false = box27679_8_gram164_left := by decide +kernel

private def box27679_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram164_run0 0 0 1 7 (-51223386516590) true).map Grid.toRows)
private def box27679_8_gram164_right : Option (Grid 12) := box27679_8_gram164_rightRows.map Grid.ofRows
private theorem box27679_8_gram164_right_eq : splitChild? row27679Orientation.signs box27679_8_gram164_run0 0 0 1 7 (-51223386516590) true = box27679_8_gram164_right := by decide +kernel

private def box27679_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram164_left.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387a187a17575a3a091a871a051a8b7a387a187a895b781a971504185bab1a5b5718571a4715471a17575a37031a397a387a1878073765398719571974173417041))).map Grid.toRows)
private def box27679_8_gram165_run0 : Option (Grid 12) := box27679_8_gram165_run0Rows.map Grid.ofRows
private theorem box27679_8_gram165_run0_eq : (box27679_8_gram164_left.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387a187a17575a3a091a871a051a8b7a387a187a895b781a971504185bab1a5b5718571a4715471a17575a37031a397a387a1878073765398719571974173417041)) = box27679_8_gram165_run0 := by decide +kernel

private def box27679_8_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram165_run0.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387))).map Grid.toRows)
private def box27679_8_gram165_run32 : Option (Grid 12) := box27679_8_gram165_run32Rows.map Grid.ofRows
private theorem box27679_8_gram165_run32_eq : (box27679_8_gram165_run0.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387)) = box27679_8_gram165_run32 := by decide +kernel

private def box27679_8_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram165_run32.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091))).map Grid.toRows)
private def box27679_8_gram165_run64 : Option (Grid 12) := box27679_8_gram165_run64Rows.map Grid.ofRows
private theorem box27679_8_gram165_run64_eq : (box27679_8_gram165_run32.bind (run row27679Orientation.signs 32 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091)) = box27679_8_gram165_run64 := by decide +kernel

private def box27679_8_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram165_run64.bind (run row27679Orientation.signs 24 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a08761758193))).map Grid.toRows)
private def box27679_8_gram165_run96 : Option (Grid 12) := box27679_8_gram165_run96Rows.map Grid.ofRows
private theorem box27679_8_gram165_run96_eq : (box27679_8_gram165_run64.bind (run row27679Orientation.signs 24 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a08761758193)) = box27679_8_gram165_run96 := by decide +kernel

private theorem box27679_8_gram165_run : box27679_8_gram164_left.bind (run row27679Orientation.signs 120 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387a187a17575a3a091a871a051a8b7a387a187a895b781a971504185bab1a5b5718571a4715471a17575a37031a397a387a1878073765398719571974173417041) = box27679_8_gram165_run96 :=
  run_from_eq row27679Orientation.signs 32 88 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387a187a17575a3a091a871a051a8b7a387a187a895b781a971504185bab1a5b5718571a4715471a17575a37031a397a387a1878073765398719571974173417041 box27679_8_gram165_run0_eq (run_from_eq row27679Orientation.signs 32 56 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387 box27679_8_gram165_run32_eq (run_from_eq row27679Orientation.signs 32 24 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091 box27679_8_gram165_run64_eq (box27679_8_gram165_run96_eq)))

private def box27679_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram165_run96 0 0 3 4 (131954462842913) false).map Grid.toRows)
private def box27679_8_gram165_left : Option (Grid 12) := box27679_8_gram165_leftRows.map Grid.ofRows
private theorem box27679_8_gram165_left_eq : splitChild? row27679Orientation.signs box27679_8_gram165_run96 0 0 3 4 (131954462842913) false = box27679_8_gram165_left := by decide +kernel

private def box27679_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram165_run96 0 0 3 4 (131954462842913) true).map Grid.toRows)
private def box27679_8_gram165_right : Option (Grid 12) := box27679_8_gram165_rightRows.map Grid.ofRows
private theorem box27679_8_gram165_right_eq : splitChild? row27679Orientation.signs box27679_8_gram165_run96 0 0 3 4 (131954462842913) true = box27679_8_gram165_right := by decide +kernel

private def box27679_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram165_left.bind (run row27679Orientation.signs 7 0xb084b06480436072768140316490))).map Grid.toRows)
private def box27679_8_gram166_run0 : Option (Grid 12) := box27679_8_gram166_run0Rows.map Grid.ofRows
private theorem box27679_8_gram166_run0_eq : (box27679_8_gram165_left.bind (run row27679Orientation.signs 7 0xb084b06480436072768140316490)) = box27679_8_gram166_run0 := by decide +kernel

private theorem box27679_8_gram166_run : box27679_8_gram165_left.bind (run row27679Orientation.signs 7 0xb084b06480436072768140316490) = box27679_8_gram166_run0 :=
  box27679_8_gram166_run0_eq

def box27679_8_gram166 : Tree 12 := .close 7 0xb084b06480436072768140316490
private theorem box27679_8_gram166_checked : box27679_8_gram166.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram165_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram166_run (by decide +kernel)

private def box27679_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram165_right.bind (run row27679Orientation.signs 10 0x90b8b09680b4b084b06480649043607276816490))).map Grid.toRows)
private def box27679_8_gram167_run0 : Option (Grid 12) := box27679_8_gram167_run0Rows.map Grid.ofRows
private theorem box27679_8_gram167_run0_eq : (box27679_8_gram165_right.bind (run row27679Orientation.signs 10 0x90b8b09680b4b084b06480649043607276816490)) = box27679_8_gram167_run0 := by decide +kernel

private theorem box27679_8_gram167_run : box27679_8_gram165_right.bind (run row27679Orientation.signs 10 0x90b8b09680b4b084b06480649043607276816490) = box27679_8_gram167_run0 :=
  box27679_8_gram167_run0_eq

def box27679_8_gram167 : Tree 12 := .close 10 0x90b8b09680b4b084b06480649043607276816490
private theorem box27679_8_gram167_checked : box27679_8_gram167.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram165_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram167_run (by decide +kernel)

def box27679_8_gram165 : Tree 12 := .split 120 0x86b984a764856175b08481936083984360727632768175815481867185718471a490327085ba86b984a7a087617581939843804376327581a871b671a0517051a490327085ba84a7a187a087a17561758193984380437581a871a05170515041a49085ba84a7a175819398437632a091b78175815481a871a051a49084a76197a187a087819398438043a4903270984085ba84a7a0878043a871b571a051a49084a7a17575a3a091a0515341a490a387a187a17575a3a091a871a051a8b7a387a187a895b781a971504185bab1a5b5718571a4715471a17575a37031a397a387a1878073765398719571974173417041 3 4 (131954462842913) box27679_8_gram166 box27679_8_gram167
private theorem box27679_8_gram165_checked : box27679_8_gram165.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram164_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram165_run box27679_8_gram165_left_eq box27679_8_gram165_right_eq box27679_8_gram166_checked box27679_8_gram167_checked

private def box27679_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram164_right.bind (run row27679Orientation.signs 32 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a375a3a6537632a091a971b5715031a4903270a097a387a187a39575a3a091a971a87153417031a8b7a397a387a187a1747653b7819571a4715471974173417041))).map Grid.toRows)
private def box27679_8_gram168_run0 : Option (Grid 12) := box27679_8_gram168_run0Rows.map Grid.ofRows
private theorem box27679_8_gram168_run0_eq : (box27679_8_gram164_right.bind (run row27679Orientation.signs 32 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a375a3a6537632a091a971b5715031a4903270a097a387a187a39575a3a091a971a87153417031a8b7a397a387a187a1747653b7819571a4715471974173417041)) = box27679_8_gram168_run0 := by decide +kernel

private def box27679_8_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram168_run0.bind (run row27679Orientation.signs 32 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a3))).map Grid.toRows)
private def box27679_8_gram168_run32 : Option (Grid 12) := box27679_8_gram168_run32Rows.map Grid.ofRows
private theorem box27679_8_gram168_run32_eq : (box27679_8_gram168_run0.bind (run row27679Orientation.signs 32 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a3)) = box27679_8_gram168_run32 := by decide +kernel

private def box27679_8_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram168_run32.bind (run row27679Orientation.signs 5 0x7062768186b960b9b084))).map Grid.toRows)
private def box27679_8_gram168_run64 : Option (Grid 12) := box27679_8_gram168_run64Rows.map Grid.ofRows
private theorem box27679_8_gram168_run64_eq : (box27679_8_gram168_run32.bind (run row27679Orientation.signs 5 0x7062768186b960b9b084)) = box27679_8_gram168_run64 := by decide +kernel

private theorem box27679_8_gram168_run : box27679_8_gram164_right.bind (run row27679Orientation.signs 69 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a375a3a6537632a091a971b5715031a4903270a097a387a187a39575a3a091a971a87153417031a8b7a397a387a187a1747653b7819571a4715471974173417041) = box27679_8_gram168_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a375a3a6537632a091a971b5715031a4903270a097a387a187a39575a3a091a971a87153417031a8b7a397a387a187a1747653b7819571a4715471974173417041 box27679_8_gram168_run0_eq (run_from_eq row27679Orientation.signs 32 5 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a3 box27679_8_gram168_run32_eq (box27679_8_gram168_run64_eq))

def box27679_8_gram168 : Tree 12 := .close 69 0x7062768186b960b9b084b06481939853984380436072b6716490984085ba60a984a761a5b084b193b083a673765380436072b781a8716471a49084a7b3a5b1a561a5a395a095a17476a375a3a6537632a091a971b5715031a4903270a097a387a187a39575a3a091a971a87153417031a8b7a397a387a187a1747653b7819571a4715471974173417041
private theorem box27679_8_gram168_checked : box27679_8_gram168.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram164_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram168_run (by decide +kernel)

def box27679_8_gram164 : Tree 12 := .split 3 0x914390434031 1 7 (-51223386516590) box27679_8_gram165 box27679_8_gram168
private theorem box27679_8_gram164_checked : box27679_8_gram164.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram163_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram164_run box27679_8_gram164_left_eq box27679_8_gram164_right_eq box27679_8_gram165_checked box27679_8_gram168_checked

private def box27679_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram163_right.bind (run row27679Orientation.signs 12 0xa490a0977094b193a0919741b384b0839143904380434031))).map Grid.toRows)
private def box27679_8_gram169_run0 : Option (Grid 12) := box27679_8_gram169_run0Rows.map Grid.ofRows
private theorem box27679_8_gram169_run0_eq : (box27679_8_gram163_right.bind (run row27679Orientation.signs 12 0xa490a0977094b193a0919741b384b0839143904380434031)) = box27679_8_gram169_run0 := by decide +kernel

private theorem box27679_8_gram169_run : box27679_8_gram163_right.bind (run row27679Orientation.signs 12 0xa490a0977094b193a0919741b384b0839143904380434031) = box27679_8_gram169_run0 :=
  box27679_8_gram169_run0_eq

private def box27679_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram169_run0 0 0 1 7 (-51223386516590) false).map Grid.toRows)
private def box27679_8_gram169_left : Option (Grid 12) := box27679_8_gram169_leftRows.map Grid.ofRows
private theorem box27679_8_gram169_left_eq : splitChild? row27679Orientation.signs box27679_8_gram169_run0 0 0 1 7 (-51223386516590) false = box27679_8_gram169_left := by decide +kernel

private def box27679_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram169_run0 0 0 1 7 (-51223386516590) true).map Grid.toRows)
private def box27679_8_gram169_right : Option (Grid 12) := box27679_8_gram169_rightRows.map Grid.ofRows
private theorem box27679_8_gram169_right_eq : splitChild? row27679Orientation.signs box27679_8_gram169_run0 0 0 1 7 (-51223386516590) true = box27679_8_gram169_right := by decide +kernel

private def box27679_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram169_left.bind (run row27679Orientation.signs 22 0x547175a35341a387a187a8715471a8b7b781b1a5b5713270a17575a370417031a397a387a187765397417341))).map Grid.toRows)
private def box27679_8_gram170_run0 : Option (Grid 12) := box27679_8_gram170_run0Rows.map Grid.ofRows
private theorem box27679_8_gram170_run0_eq : (box27679_8_gram169_left.bind (run row27679Orientation.signs 22 0x547175a35341a387a187a8715471a8b7b781b1a5b5713270a17575a370417031a397a387a187765397417341)) = box27679_8_gram170_run0 := by decide +kernel

private theorem box27679_8_gram170_run : box27679_8_gram169_left.bind (run row27679Orientation.signs 22 0x547175a35341a387a187a8715471a8b7b781b1a5b5713270a17575a370417031a397a387a187765397417341) = box27679_8_gram170_run0 :=
  box27679_8_gram170_run0_eq

private def box27679_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram170_run0 0 0 3 4 (141975575303979) false).map Grid.toRows)
private def box27679_8_gram170_left : Option (Grid 12) := box27679_8_gram170_leftRows.map Grid.ofRows
private theorem box27679_8_gram170_left_eq : splitChild? row27679Orientation.signs box27679_8_gram170_run0 0 0 3 4 (141975575303979) false = box27679_8_gram170_left := by decide +kernel

private def box27679_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram170_run0 0 0 3 4 (141975575303979) true).map Grid.toRows)
private def box27679_8_gram170_right : Option (Grid 12) := box27679_8_gram170_rightRows.map Grid.ofRows
private theorem box27679_8_gram170_right_eq : splitChild? row27679Orientation.signs box27679_8_gram170_run0 0 0 3 4 (141975575303979) true = box27679_8_gram170_right := by decide +kernel

private def box27679_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram170_left.bind (run row27679Orientation.signs 28 0x972092a69265a673a2735273a953957192709576a39576a375a375635263a6537632a971957197413270a397a38791437341534170414031))).map Grid.toRows)
private def box27679_8_gram171_run0 : Option (Grid 12) := box27679_8_gram171_run0Rows.map Grid.ofRows
private theorem box27679_8_gram171_run0_eq : (box27679_8_gram170_left.bind (run row27679Orientation.signs 28 0x972092a69265a673a2735273a953957192709576a39576a375a375635263a6537632a971957197413270a397a38791437341534170414031)) = box27679_8_gram171_run0 := by decide +kernel

private theorem box27679_8_gram171_run : box27679_8_gram170_left.bind (run row27679Orientation.signs 28 0x972092a69265a673a2735273a953957192709576a39576a375a375635263a6537632a971957197413270a397a38791437341534170414031) = box27679_8_gram171_run0 :=
  box27679_8_gram171_run0_eq

def box27679_8_gram171 : Tree 12 := .close 28 0x972092a69265a673a2735273a953957192709576a39576a375a375635263a6537632a971957197413270a397a38791437341534170414031
private theorem box27679_8_gram171_checked : box27679_8_gram171.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram170_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram171_run (by decide +kernel)

private def box27679_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram170_right.bind (run row27679Orientation.signs 29 0x10636043607276b1b78164716371b1a561a5a17575a3a673617375637632b571a3713270a387a17575a3b1937563914376327341534170414031))).map Grid.toRows)
private def box27679_8_gram172_run0 : Option (Grid 12) := box27679_8_gram172_run0Rows.map Grid.ofRows
private theorem box27679_8_gram172_run0_eq : (box27679_8_gram170_right.bind (run row27679Orientation.signs 29 0x10636043607276b1b78164716371b1a561a5a17575a3a673617375637632b571a3713270a387a17575a3b1937563914376327341534170414031)) = box27679_8_gram172_run0 := by decide +kernel

private theorem box27679_8_gram172_run : box27679_8_gram170_right.bind (run row27679Orientation.signs 29 0x10636043607276b1b78164716371b1a561a5a17575a3a673617375637632b571a3713270a387a17575a3b1937563914376327341534170414031) = box27679_8_gram172_run0 :=
  box27679_8_gram172_run0_eq

def box27679_8_gram172 : Tree 12 := .close 29 0x10636043607276b1b78164716371b1a561a5a17575a3a673617375637632b571a3713270a387a17575a3b1937563914376327341534170414031
private theorem box27679_8_gram172_checked : box27679_8_gram172.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram170_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram172_run (by decide +kernel)

def box27679_8_gram170 : Tree 12 := .split 22 0x547175a35341a387a187a8715471a8b7b781b1a5b5713270a17575a370417031a397a387a187765397417341 3 4 (141975575303979) box27679_8_gram171 box27679_8_gram172
private theorem box27679_8_gram170_checked : box27679_8_gram170.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram169_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram170_run box27679_8_gram170_left_eq box27679_8_gram170_right_eq box27679_8_gram171_checked box27679_8_gram172_checked

private def box27679_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram169_right.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632a0917581a971a490327085baa097a387a18775a3b593a091b781a871b5418541534170417031a8b7a397a387a187b174a1747653b7819571a471547197417341))).map Grid.toRows)
private def box27679_8_gram173_run0 : Option (Grid 12) := box27679_8_gram173_run0Rows.map Grid.ofRows
private theorem box27679_8_gram173_run0_eq : (box27679_8_gram169_right.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632a0917581a971a490327085baa097a387a18775a3b593a091b781a871b5418541534170417031a8b7a397a387a187b174a1747653b7819571a471547197417341)) = box27679_8_gram173_run0 := by decide +kernel

private def box27679_8_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram173_run0.bind (run row27679Orientation.signs 23 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632))).map Grid.toRows)
private def box27679_8_gram173_run32 : Option (Grid 12) := box27679_8_gram173_run32Rows.map Grid.ofRows
private theorem box27679_8_gram173_run32_eq : (box27679_8_gram173_run0.bind (run row27679Orientation.signs 23 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632)) = box27679_8_gram173_run32 := by decide +kernel

private theorem box27679_8_gram173_run : box27679_8_gram169_right.bind (run row27679Orientation.signs 55 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632a0917581a971a490327085baa097a387a18775a3b593a091b781a871b5418541534170417031a8b7a397a387a187b174a1747653b7819571a471547197417341) = box27679_8_gram173_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632a0917581a971a490327085baa097a387a18775a3b593a091b781a871b5418541534170417031a8b7a397a387a187b174a1747653b7819571a471547197417341 box27679_8_gram173_run0_eq (box27679_8_gram173_run32_eq)

def box27679_8_gram173 : Tree 12 := .close 55 0x706276b1b781b14060b9b09661a5b084a174b064a6736072b671647160a984a761a5a395a6736173a65376537632a0917581a971a490327085baa097a387a18775a3b593a091b781a871b5418541534170417031a8b7a397a387a187b174a1747653b7819571a471547197417341
private theorem box27679_8_gram173_checked : box27679_8_gram173.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram173_run (by decide +kernel)

def box27679_8_gram169 : Tree 12 := .split 12 0xa490a0977094b193a0919741b384b0839143904380434031 1 7 (-51223386516590) box27679_8_gram170 box27679_8_gram173
private theorem box27679_8_gram169_checked : box27679_8_gram169.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram163_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram169_run box27679_8_gram169_left_eq box27679_8_gram169_right_eq box27679_8_gram170_checked box27679_8_gram173_checked

def box27679_8_gram163 : Tree 12 := .split 0 0x0 3 4 (136965019073446) box27679_8_gram164 box27679_8_gram169
private theorem box27679_8_gram163_checked : box27679_8_gram163.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram162_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram163_run box27679_8_gram163_left_eq box27679_8_gram163_right_eq box27679_8_gram164_checked box27679_8_gram169_checked

private def box27679_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram162_right.bind (run row27679Orientation.signs 32 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a0515041703185ba738576536043504375815481b571857185baa3b8a8b7b593645375a1b781b541a3415341a187a8b4b384b174a1749571a4718471547197417341))).map Grid.toRows)
private def box27679_8_gram174_run0 : Option (Grid 12) := box27679_8_gram174_run0Rows.map Grid.ofRows
private theorem box27679_8_gram174_run0_eq : (box27679_8_gram162_right.bind (run row27679Orientation.signs 32 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a0515041703185ba738576536043504375815481b571857185baa3b8a8b7b593645375a1b781b541a3415341a187a8b4b384b174a1749571a4718471547197417341)) = box27679_8_gram174_run0 := by decide +kernel

private def box27679_8_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram174_run0.bind (run row27679Orientation.signs 18 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a051))).map Grid.toRows)
private def box27679_8_gram174_run32 : Option (Grid 12) := box27679_8_gram174_run32Rows.map Grid.ofRows
private theorem box27679_8_gram174_run32_eq : (box27679_8_gram174_run0.bind (run row27679Orientation.signs 18 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a051)) = box27679_8_gram174_run32 := by decide +kernel

private theorem box27679_8_gram174_run : box27679_8_gram162_right.bind (run row27679Orientation.signs 50 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a0515041703185ba738576536043504375815481b571857185baa3b8a8b7b593645375a1b781b541a3415341a187a8b4b384b174a1749571a4718471547197417341) = box27679_8_gram174_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a0515041703185ba738576536043504375815481b571857185baa3b8a8b7b593645375a1b781b541a3415341a187a8b4b384b174a1749571a4718471547197417341 box27679_8_gram174_run0_eq (box27679_8_gram174_run32_eq)

def box27679_8_gram174 : Tree 12 := .close 50 0x32753265527352637362763232a0a087a096a395a974a6537653607270627581a471a0515041703185ba738576536043504375815481b571857185baa3b8a8b7b593645375a1b781b541a3415341a187a8b4b384b174a1749571a4718471547197417341
private theorem box27679_8_gram174_checked : box27679_8_gram174.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram174_run (by decide +kernel)

def box27679_8_gram162 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-41559269143757) box27679_8_gram163 box27679_8_gram174
theorem box27679_8_gram162_checked : box27679_8_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram161_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram162_run box27679_8_gram162_left_eq box27679_8_gram162_right_eq box27679_8_gram163_checked box27679_8_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
