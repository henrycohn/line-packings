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
private theorem box27679_8_gram33_run : box27679_8_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram15_right

private def box27679_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram15_right 0 0 3 4 (88515363582460) false).map Grid.toRows)
private def box27679_8_gram33_left : Option (Grid 12) := box27679_8_gram33_leftRows.map Grid.ofRows
private theorem box27679_8_gram33_left_eq : splitChild? row27679Orientation.signs box27679_8_gram15_right 0 0 3 4 (88515363582460) false = box27679_8_gram33_left := by decide +kernel

private def box27679_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram15_right 0 0 3 4 (88515363582460) true).map Grid.toRows)
private def box27679_8_gram33_right : Option (Grid 12) := box27679_8_gram33_rightRows.map Grid.ofRows
private theorem box27679_8_gram33_right_eq : splitChild? row27679Orientation.signs box27679_8_gram15_right 0 0 3 4 (88515363582460) true = box27679_8_gram33_right := by decide +kernel

private def box27679_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram33_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431))).map Grid.toRows)
private def box27679_8_gram34_run0 : Option (Grid 12) := box27679_8_gram34_run0Rows.map Grid.ofRows
private theorem box27679_8_gram34_run0_eq : (box27679_8_gram33_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431)) = box27679_8_gram34_run0 := by decide +kernel

private theorem box27679_8_gram34_run : box27679_8_gram33_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431) = box27679_8_gram34_run0 :=
  box27679_8_gram34_run0_eq

def box27679_8_gram34 : Tree 12 := .close 8 0x319663b46194b384b364649391436431
private theorem box27679_8_gram34_checked : box27679_8_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram34_run (by decide +kernel)

private def box27679_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram33_right.bind (run row27679Orientation.signs 4 0x6493914350434031))).map Grid.toRows)
private def box27679_8_gram35_run0 : Option (Grid 12) := box27679_8_gram35_run0Rows.map Grid.ofRows
private theorem box27679_8_gram35_run0_eq : (box27679_8_gram33_right.bind (run row27679Orientation.signs 4 0x6493914350434031)) = box27679_8_gram35_run0 := by decide +kernel

private theorem box27679_8_gram35_run : box27679_8_gram33_right.bind (run row27679Orientation.signs 4 0x6493914350434031) = box27679_8_gram35_run0 :=
  box27679_8_gram35_run0_eq

private def box27679_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram35_run0 0 0 1 7 (-41559269143757) false).map Grid.toRows)
private def box27679_8_gram35_left : Option (Grid 12) := box27679_8_gram35_leftRows.map Grid.ofRows
private theorem box27679_8_gram35_left_eq : splitChild? row27679Orientation.signs box27679_8_gram35_run0 0 0 1 7 (-41559269143757) false = box27679_8_gram35_left := by decide +kernel

private def box27679_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram35_run0 0 0 1 7 (-41559269143757) true).map Grid.toRows)
private def box27679_8_gram35_right : Option (Grid 12) := box27679_8_gram35_rightRows.map Grid.ofRows
private theorem box27679_8_gram35_right_eq : splitChild? row27679Orientation.signs box27679_8_gram35_run0 0 0 1 7 (-41559269143757) true = box27679_8_gram35_right := by decide +kernel

private theorem box27679_8_gram36_run : box27679_8_gram35_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram35_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram35_left

private def box27679_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram35_left 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram36_left : Option (Grid 12) := box27679_8_gram36_leftRows.map Grid.ofRows
private theorem box27679_8_gram36_left_eq : splitChild? row27679Orientation.signs box27679_8_gram35_left 0 0 3 4 (107729635097420) false = box27679_8_gram36_left := by decide +kernel

private def box27679_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram35_left 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram36_right : Option (Grid 12) := box27679_8_gram36_rightRows.map Grid.ofRows
private theorem box27679_8_gram36_right_eq : splitChild? row27679Orientation.signs box27679_8_gram35_left 0 0 3 4 (107729635097420) true = box27679_8_gram36_right := by decide +kernel

private def box27679_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram36_left.bind (run row27679Orientation.signs 32 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493819398538543b78185ba63b9a8b7b5935493b19381939843b643b7819571974185419840b740b140b1966194b384b084b3646493b08391438043643154314031))).map Grid.toRows)
private def box27679_8_gram37_run0 : Option (Grid 12) := box27679_8_gram37_run0Rows.map Grid.ofRows
private theorem box27679_8_gram37_run0_eq : (box27679_8_gram36_left.bind (run row27679Orientation.signs 32 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493819398538543b78185ba63b9a8b7b5935493b19381939843b643b7819571974185419840b740b140b1966194b384b084b3646493b08391438043643154314031)) = box27679_8_gram37_run0 := by decide +kernel

private def box27679_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram37_run0.bind (run row27679Orientation.signs 16 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493))).map Grid.toRows)
private def box27679_8_gram37_run32 : Option (Grid 12) := box27679_8_gram37_run32Rows.map Grid.ofRows
private theorem box27679_8_gram37_run32_eq : (box27679_8_gram37_run0.bind (run row27679Orientation.signs 16 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493)) = box27679_8_gram37_run32 := by decide +kernel

private theorem box27679_8_gram37_run : box27679_8_gram36_left.bind (run row27679Orientation.signs 48 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493819398538543b78185ba63b9a8b7b5935493b19381939843b643b7819571974185419840b740b140b1966194b384b084b3646493b08391438043643154314031) = box27679_8_gram37_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493819398538543b78185ba63b9a8b7b5935493b19381939843b643b7819571974185419840b740b140b1966194b384b084b3646493b08391438043643154314031 box27679_8_gram37_run0_eq (box27679_8_gram37_run32_eq)

def box27679_8_gram37 : Tree 12 := .close 48 0x7310738553847054548370627681758154816081756185ba86b9a8b761946493819398538543b78185ba63b9a8b7b5935493b19381939843b643b7819571974185419840b740b140b1966194b384b084b3646493b08391438043643154314031
private theorem box27679_8_gram37_checked : box27679_8_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram37_run (by decide +kernel)

private def box27679_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram36_right.bind (run row27679Orientation.signs 8 0xb193b643b384b1846193914390434031))).map Grid.toRows)
private def box27679_8_gram38_run0 : Option (Grid 12) := box27679_8_gram38_run0Rows.map Grid.ofRows
private theorem box27679_8_gram38_run0_eq : (box27679_8_gram36_right.bind (run row27679Orientation.signs 8 0xb193b643b384b1846193914390434031)) = box27679_8_gram38_run0 := by decide +kernel

private theorem box27679_8_gram38_run : box27679_8_gram36_right.bind (run row27679Orientation.signs 8 0xb193b643b384b1846193914390434031) = box27679_8_gram38_run0 :=
  box27679_8_gram38_run0_eq

private def box27679_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram38_run0 0 0 1 7 (-51223386516590) false).map Grid.toRows)
private def box27679_8_gram38_left : Option (Grid 12) := box27679_8_gram38_leftRows.map Grid.ofRows
private theorem box27679_8_gram38_left_eq : splitChild? row27679Orientation.signs box27679_8_gram38_run0 0 0 1 7 (-51223386516590) false = box27679_8_gram38_left := by decide +kernel

private def box27679_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram38_run0 0 0 1 7 (-51223386516590) true).map Grid.toRows)
private def box27679_8_gram38_right : Option (Grid 12) := box27679_8_gram38_rightRows.map Grid.ofRows
private theorem box27679_8_gram38_right_eq : splitChild? row27679Orientation.signs box27679_8_gram38_run0 0 0 1 7 (-51223386516590) true = box27679_8_gram38_right := by decide +kernel

private def box27679_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram38_left.bind (run row27679Orientation.signs 5 0x32707031827173417041))).map Grid.toRows)
private def box27679_8_gram39_run0 : Option (Grid 12) := box27679_8_gram39_run0Rows.map Grid.ofRows
private theorem box27679_8_gram39_run0_eq : (box27679_8_gram38_left.bind (run row27679Orientation.signs 5 0x32707031827173417041)) = box27679_8_gram39_run0 := by decide +kernel

private theorem box27679_8_gram39_run : box27679_8_gram38_left.bind (run row27679Orientation.signs 5 0x32707031827173417041) = box27679_8_gram39_run0 :=
  box27679_8_gram39_run0_eq

private def box27679_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram39_run0 0 0 3 4 (117336770854900) false).map Grid.toRows)
private def box27679_8_gram39_left : Option (Grid 12) := box27679_8_gram39_leftRows.map Grid.ofRows
private theorem box27679_8_gram39_left_eq : splitChild? row27679Orientation.signs box27679_8_gram39_run0 0 0 3 4 (117336770854900) false = box27679_8_gram39_left := by decide +kernel

private def box27679_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram39_run0 0 0 3 4 (117336770854900) true).map Grid.toRows)
private def box27679_8_gram39_right : Option (Grid 12) := box27679_8_gram39_rightRows.map Grid.ofRows
private theorem box27679_8_gram39_right_eq : splitChild? row27679Orientation.signs box27679_8_gram39_run0 0 0 3 4 (117336770854900) true = box27679_8_gram39_right := by decide +kernel

private def box27679_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram39_left.bind (run row27679Orientation.signs 32 0x7620761061976072706276816081867176212180762086b9609481939843b64360438271974170312180984021406493619382739143814380437341704164314031))).map Grid.toRows)
private def box27679_8_gram40_run0 : Option (Grid 12) := box27679_8_gram40_run0Rows.map Grid.ofRows
private theorem box27679_8_gram40_run0_eq : (box27679_8_gram39_left.bind (run row27679Orientation.signs 32 0x7620761061976072706276816081867176212180762086b9609481939843b64360438271974170312180984021406493619382739143814380437341704164314031)) = box27679_8_gram40_run0 := by decide +kernel

private def box27679_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram40_run0.bind (run row27679Orientation.signs 1 0x7620))).map Grid.toRows)
private def box27679_8_gram40_run32 : Option (Grid 12) := box27679_8_gram40_run32Rows.map Grid.ofRows
private theorem box27679_8_gram40_run32_eq : (box27679_8_gram40_run0.bind (run row27679Orientation.signs 1 0x7620)) = box27679_8_gram40_run32 := by decide +kernel

private theorem box27679_8_gram40_run : box27679_8_gram39_left.bind (run row27679Orientation.signs 33 0x7620761061976072706276816081867176212180762086b9609481939843b64360438271974170312180984021406493619382739143814380437341704164314031) = box27679_8_gram40_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x7620761061976072706276816081867176212180762086b9609481939843b64360438271974170312180984021406493619382739143814380437341704164314031 box27679_8_gram40_run0_eq (box27679_8_gram40_run32_eq)

def box27679_8_gram40 : Tree 12 := .close 33 0x7620761061976072706276816081867176212180762086b9609481939843b64360438271974170312180984021406493619382739143814380437341704164314031
private theorem box27679_8_gram40_checked : box27679_8_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram40_run (by decide +kernel)

private def box27679_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram39_right.bind (run row27679Orientation.signs 32 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471a490a8b7a187a087a095b384a97382735043b78184713270a897a397a197a097a387a8b4819398439571a4719741903170319840609491438043734170414031))).map Grid.toRows)
private def box27679_8_gram41_run0 : Option (Grid 12) := box27679_8_gram41_run0Rows.map Grid.ofRows
private theorem box27679_8_gram41_run0_eq : (box27679_8_gram39_right.bind (run row27679Orientation.signs 32 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471a490a8b7a187a087a095b384a97382735043b78184713270a897a397a197a097a387a8b4819398439571a4719741903170319840609491438043734170414031)) = box27679_8_gram41_run0 := by decide +kernel

private def box27679_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram41_run0.bind (run row27679Orientation.signs 32 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471))).map Grid.toRows)
private def box27679_8_gram41_run32 : Option (Grid 12) := box27679_8_gram41_run32Rows.map Grid.ofRows
private theorem box27679_8_gram41_run32_eq : (box27679_8_gram41_run0.bind (run row27679Orientation.signs 32 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471)) = box27679_8_gram41_run32 := by decide +kernel

private def box27679_8_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram41_run32.bind (run row27679Orientation.signs 13 0xa096a6858675a0746072706276327681758186718571a4717621))).map Grid.toRows)
private def box27679_8_gram41_run64 : Option (Grid 12) := box27679_8_gram41_run64Rows.map Grid.ofRows
private theorem box27679_8_gram41_run64_eq : (box27679_8_gram41_run32.bind (run row27679Orientation.signs 13 0xa096a6858675a0746072706276327681758186718571a4717621)) = box27679_8_gram41_run64 := by decide +kernel

private theorem box27679_8_gram41_run : box27679_8_gram39_right.bind (run row27679Orientation.signs 77 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471a490a8b7a187a087a095b384a97382735043b78184713270a897a397a197a097a387a8b4819398439571a4719741903170319840609491438043734170414031) = box27679_8_gram41_run64 :=
  run_from_eq row27679Orientation.signs 32 45 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471a490a8b7a187a087a095b384a97382735043b78184713270a897a397a197a097a387a8b4819398439571a4719741903170319840609491438043734170414031 box27679_8_gram41_run0_eq (run_from_eq row27679Orientation.signs 32 13 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471 box27679_8_gram41_run32_eq (box27679_8_gram41_run64_eq))

def box27679_8_gram41 : Tree 12 := .close 77 0xa096a6858675a0746072706276327681758186718571a4717621a4902180762085ba86b960a9a18761a5a695a17595a375a38193a65398438043a091a971a871b57184a7a387a187a395a095a17575a3b193b64375a1a971a471a490a8b7a187a087a095b384a97382735043b78184713270a897a397a197a097a387a8b4819398439571a4719741903170319840609491438043734170414031
private theorem box27679_8_gram41_checked : box27679_8_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram41_run (by decide +kernel)

def box27679_8_gram39 : Tree 12 := .split 5 0x32707031827173417041 3 4 (117336770854900) box27679_8_gram40 box27679_8_gram41
private theorem box27679_8_gram39_checked : box27679_8_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram39_run box27679_8_gram39_left_eq box27679_8_gram39_right_eq box27679_8_gram40_checked box27679_8_gram41_checked

private def box27679_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram38_right.bind (run row27679Orientation.signs 32 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871b571547185baa1757581b57185ba7581a871b571857185baa17575a1a871b571a187a17575a1a871a187b781a8b7a175b174b7819571b7419741754173417041))).map Grid.toRows)
private def box27679_8_gram42_run0 : Option (Grid 12) := box27679_8_gram42_run0Rows.map Grid.ofRows
private theorem box27679_8_gram42_run0_eq : (box27679_8_gram38_right.bind (run row27679Orientation.signs 32 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871b571547185baa1757581b57185ba7581a871b571857185baa17575a1a871b571a187a17575a1a871a187b781a8b7a175b174b7819571b7419741754173417041)) = box27679_8_gram42_run0 := by decide +kernel

private def box27679_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram42_run0.bind (run row27679Orientation.signs 32 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871))).map Grid.toRows)
private def box27679_8_gram42_run32 : Option (Grid 12) := box27679_8_gram42_run32Rows.map Grid.ofRows
private theorem box27679_8_gram42_run32_eq : (box27679_8_gram42_run0.bind (run row27679Orientation.signs 32 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871)) = box27679_8_gram42_run32 := by decide +kernel

private def box27679_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram42_run32.bind (run row27679Orientation.signs 16 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087))).map Grid.toRows)
private def box27679_8_gram42_run64 : Option (Grid 12) := box27679_8_gram42_run64Rows.map Grid.ofRows
private theorem box27679_8_gram42_run64_eq : (box27679_8_gram42_run32.bind (run row27679Orientation.signs 16 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087)) = box27679_8_gram42_run64 := by decide +kernel

private theorem box27679_8_gram42_run : box27679_8_gram38_right.bind (run row27679Orientation.signs 80 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871b571547185baa1757581b57185ba7581a871b571857185baa17575a1a871b571a187a17575a1a871a187b781a8b7a175b174b7819571b7419741754173417041) = box27679_8_gram42_run64 :=
  run_from_eq row27679Orientation.signs 32 48 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871b571547185baa1757581b57185ba7581a871b571857185baa17575a1a871b571a187a17575a1a871a187b781a8b7a175b174b7819571b7419741754173417041 box27679_8_gram42_run0_eq (run_from_eq row27679Orientation.signs 32 16 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871 box27679_8_gram42_run32_eq (box27679_8_gram42_run64_eq))

private def box27679_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram42_run64 0 0 3 4 (117336770854900) false).map Grid.toRows)
private def box27679_8_gram42_left : Option (Grid 12) := box27679_8_gram42_leftRows.map Grid.ofRows
private theorem box27679_8_gram42_left_eq : splitChild? row27679Orientation.signs box27679_8_gram42_run64 0 0 3 4 (117336770854900) false = box27679_8_gram42_left := by decide +kernel

private def box27679_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram42_run64 0 0 3 4 (117336770854900) true).map Grid.toRows)
private def box27679_8_gram42_right : Option (Grid 12) := box27679_8_gram42_rightRows.map Grid.ofRows
private theorem box27679_8_gram42_right_eq : splitChild? row27679Orientation.signs box27679_8_gram42_run64 0 0 3 4 (117336770854900) true = box27679_8_gram42_right := by decide +kernel

private def box27679_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram42_left.bind (run row27679Orientation.signs 25 0x87617621618021808270861086b971858175805481936193548398539843b643914380436072768175818571847170514031))).map Grid.toRows)
private def box27679_8_gram43_run0 : Option (Grid 12) := box27679_8_gram43_run0Rows.map Grid.ofRows
private theorem box27679_8_gram43_run0_eq : (box27679_8_gram42_left.bind (run row27679Orientation.signs 25 0x87617621618021808270861086b971858175805481936193548398539843b643914380436072768175818571847170514031)) = box27679_8_gram43_run0 := by decide +kernel

private theorem box27679_8_gram43_run : box27679_8_gram42_left.bind (run row27679Orientation.signs 25 0x87617621618021808270861086b971858175805481936193548398539843b643914380436072768175818571847170514031) = box27679_8_gram43_run0 :=
  box27679_8_gram43_run0_eq

def box27679_8_gram43 : Tree 12 := .close 25 0x87617621618021808270861086b971858175805481936193548398539843b643914380436072768175818571847170514031
private theorem box27679_8_gram43_checked : box27679_8_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram43_run (by decide +kernel)

private def box27679_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram42_right.bind (run row27679Orientation.signs 14 0x70627681703186b97385618581939853865398439143604385715341))).map Grid.toRows)
private def box27679_8_gram44_run0 : Option (Grid 12) := box27679_8_gram44_run0Rows.map Grid.ofRows
private theorem box27679_8_gram44_run0_eq : (box27679_8_gram42_right.bind (run row27679Orientation.signs 14 0x70627681703186b97385618581939853865398439143604385715341)) = box27679_8_gram44_run0 := by decide +kernel

private theorem box27679_8_gram44_run : box27679_8_gram42_right.bind (run row27679Orientation.signs 14 0x70627681703186b97385618581939853865398439143604385715341) = box27679_8_gram44_run0 :=
  box27679_8_gram44_run0_eq

def box27679_8_gram44 : Tree 12 := .close 14 0x70627681703186b97385618581939853865398439143604385715341
private theorem box27679_8_gram44_checked : box27679_8_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram44_run (by decide +kernel)

def box27679_8_gram42 : Tree 12 := .split 80 0x85ba86b984a78193985386539843758154815081a871b571a49085ba84a7a087b18481939843a871b57170517031a4909840a0877385a1755084804375815471a051703185ba84a77385a1757581b5718571a471a490a05185ba50437581a871b571547185baa1757581b57185ba7581a871b571857185baa17575a1a871b571a187a17575a1a871a187b781a8b7a175b174b7819571b7419741754173417041 3 4 (117336770854900) box27679_8_gram43 box27679_8_gram44
private theorem box27679_8_gram42_checked : box27679_8_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram42_run box27679_8_gram42_left_eq box27679_8_gram42_right_eq box27679_8_gram43_checked box27679_8_gram44_checked

def box27679_8_gram38 : Tree 12 := .split 8 0xb193b643b384b1846193914390434031 1 7 (-51223386516590) box27679_8_gram39 box27679_8_gram42
private theorem box27679_8_gram38_checked : box27679_8_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram38_run box27679_8_gram38_left_eq box27679_8_gram38_right_eq box27679_8_gram39_checked box27679_8_gram42_checked

def box27679_8_gram36 : Tree 12 := .split 0 0x0 3 4 (107729635097420) box27679_8_gram37 box27679_8_gram38
private theorem box27679_8_gram36_checked : box27679_8_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram36_run box27679_8_gram36_left_eq box27679_8_gram36_right_eq box27679_8_gram37_checked box27679_8_gram38_checked

private def box27679_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram35_right.bind (run row27679Orientation.signs 32 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b3715371534170317385b0835043758154818571805185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a471847154717341))).map Grid.toRows)
private def box27679_8_gram45_run0 : Option (Grid 12) := box27679_8_gram45_run0Rows.map Grid.ofRows
private theorem box27679_8_gram45_run0_eq : (box27679_8_gram35_right.bind (run row27679Orientation.signs 32 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b3715371534170317385b0835043758154818571805185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a471847154717341)) = box27679_8_gram45_run0 := by decide +kernel

private def box27679_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram45_run0.bind (run row27679Orientation.signs 32 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b37153715341))).map Grid.toRows)
private def box27679_8_gram45_run32 : Option (Grid 12) := box27679_8_gram45_run32Rows.map Grid.ofRows
private theorem box27679_8_gram45_run32_eq : (box27679_8_gram45_run0.bind (run row27679Orientation.signs 32 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b37153715341)) = box27679_8_gram45_run32 := by decide +kernel

private def box27679_8_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram45_run32.bind (run row27679Orientation.signs 22 0x6175b06476536043607270626471537170515031b4906130762060b973856175b06476536072706264715371))).map Grid.toRows)
private def box27679_8_gram45_run64 : Option (Grid 12) := box27679_8_gram45_run64Rows.map Grid.ofRows
private theorem box27679_8_gram45_run64_eq : (box27679_8_gram45_run32.bind (run row27679Orientation.signs 22 0x6175b06476536043607270626471537170515031b4906130762060b973856175b06476536072706264715371)) = box27679_8_gram45_run64 := by decide +kernel

private theorem box27679_8_gram45_run : box27679_8_gram35_right.bind (run row27679Orientation.signs 86 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b3715371534170317385b0835043758154818571805185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a471847154717341) = box27679_8_gram45_run64 :=
  run_from_eq row27679Orientation.signs 32 54 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b3715371534170317385b0835043758154818571805185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a471847154717341 box27679_8_gram45_run0_eq (run_from_eq row27679Orientation.signs 32 22 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b37153715341 box27679_8_gram45_run32_eq (box27679_8_gram45_run64_eq))

private def box27679_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram45_run64 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram45_left : Option (Grid 12) := box27679_8_gram45_leftRows.map Grid.ofRows
private theorem box27679_8_gram45_left_eq : splitChild? row27679Orientation.signs box27679_8_gram45_run64 0 0 3 4 (107729635097420) false = box27679_8_gram45_left := by decide +kernel

private def box27679_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram45_run64 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram45_right : Option (Grid 12) := box27679_8_gram45_rightRows.map Grid.ofRows
private theorem box27679_8_gram45_right_eq : splitChild? row27679Orientation.signs box27679_8_gram45_run64 0 0 3 4 (107729635097420) true = box27679_8_gram45_right := by decide +kernel

private def box27679_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram45_left.bind (run row27679Orientation.signs 3 0x436063406430))).map Grid.toRows)
private def box27679_8_gram46_run0 : Option (Grid 12) := box27679_8_gram46_run0Rows.map Grid.ofRows
private theorem box27679_8_gram46_run0_eq : (box27679_8_gram45_left.bind (run row27679Orientation.signs 3 0x436063406430)) = box27679_8_gram46_run0 := by decide +kernel

private theorem box27679_8_gram46_run : box27679_8_gram45_left.bind (run row27679Orientation.signs 3 0x436063406430) = box27679_8_gram46_run0 :=
  box27679_8_gram46_run0_eq

def box27679_8_gram46 : Tree 12 := .close 3 0x436063406430
private theorem box27679_8_gram46_checked : box27679_8_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram46_run (by decide +kernel)

private def box27679_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram45_right.bind (run row27679Orientation.signs 26 0x604360727681705143606340643060b9618586b4b0646493b04390436072867164715061705150314031b490b640613076206310))).map Grid.toRows)
private def box27679_8_gram47_run0 : Option (Grid 12) := box27679_8_gram47_run0Rows.map Grid.ofRows
private theorem box27679_8_gram47_run0_eq : (box27679_8_gram45_right.bind (run row27679Orientation.signs 26 0x604360727681705143606340643060b9618586b4b0646493b04390436072867164715061705150314031b490b640613076206310)) = box27679_8_gram47_run0 := by decide +kernel

private theorem box27679_8_gram47_run : box27679_8_gram45_right.bind (run row27679Orientation.signs 26 0x604360727681705143606340643060b9618586b4b0646493b04390436072867164715061705150314031b490b640613076206310) = box27679_8_gram47_run0 :=
  box27679_8_gram47_run0_eq

def box27679_8_gram47 : Tree 12 := .close 26 0x604360727681705143606340643060b9618586b4b0646493b04390436072867164715061705150314031b490b640613076206310
private theorem box27679_8_gram47_checked : box27679_8_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram47_run (by decide +kernel)

def box27679_8_gram45 : Tree 12 := .split 86 0x6175b06476536043607270626471537170515031b4906130762060b973856175b0647653607270626471537170515031b64061406130762073857653607270625371705150317385b08480737653604353717385537164857385537173858653b04385718471b3715371534170317385b0835043758154818571805185ba75a1b571a8b7b1a7a17575a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a471847154717341 3 4 (107729635097420) box27679_8_gram46 box27679_8_gram47
private theorem box27679_8_gram45_checked : box27679_8_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram45_run box27679_8_gram45_left_eq box27679_8_gram45_right_eq box27679_8_gram46_checked box27679_8_gram47_checked

def box27679_8_gram35 : Tree 12 := .split 4 0x6493914350434031 1 7 (-41559269143757) box27679_8_gram36 box27679_8_gram45
private theorem box27679_8_gram35_checked : box27679_8_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram35_run box27679_8_gram35_left_eq box27679_8_gram35_right_eq box27679_8_gram36_checked box27679_8_gram45_checked

def box27679_8_gram33 : Tree 12 := .split 0 0x0 3 4 (88515363582460) box27679_8_gram34 box27679_8_gram35
theorem box27679_8_gram33_checked : box27679_8_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram33_run box27679_8_gram33_left_eq box27679_8_gram33_right_eq box27679_8_gram34_checked box27679_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
