module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram264_left.bind (run row27679Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27679_12_gram265_run0 : Option (Grid 12) := box27679_12_gram265_run0Rows.map Grid.ofRows
private theorem box27679_12_gram265_run0_eq : (box27679_12_gram264_left.bind (run row27679Orientation.signs 1 0xa187)) = box27679_12_gram265_run0 := by decide +kernel

private theorem box27679_12_gram265_run : box27679_12_gram264_left.bind (run row27679Orientation.signs 1 0xa187) = box27679_12_gram265_run0 :=
  box27679_12_gram265_run0_eq

private def box27679_12_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram265_run0 0 0 3 4 (136376148638896) false).map Grid.toRows)
private def box27679_12_gram265_left : Option (Grid 12) := box27679_12_gram265_leftRows.map Grid.ofRows
private theorem box27679_12_gram265_left_eq : splitChild? row27679Orientation.signs box27679_12_gram265_run0 0 0 3 4 (136376148638896) false = box27679_12_gram265_left := by decide +kernel

private def box27679_12_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram265_run0 0 0 3 4 (136376148638896) true).map Grid.toRows)
private def box27679_12_gram265_right : Option (Grid 12) := box27679_12_gram265_rightRows.map Grid.ofRows
private theorem box27679_12_gram265_right_eq : splitChild? row27679Orientation.signs box27679_12_gram265_run0 0 0 3 4 (136376148638896) true = box27679_12_gram265_right := by decide +kernel

private def box27679_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram265_left.bind (run row27679Orientation.signs 14 0xa095a0915091a9719571a05197415041a1755493b193914390434031))).map Grid.toRows)
private def box27679_12_gram266_run0 : Option (Grid 12) := box27679_12_gram266_run0Rows.map Grid.ofRows
private theorem box27679_12_gram266_run0_eq : (box27679_12_gram265_left.bind (run row27679Orientation.signs 14 0xa095a0915091a9719571a05197415041a1755493b193914390434031)) = box27679_12_gram266_run0 := by decide +kernel

private theorem box27679_12_gram266_run : box27679_12_gram265_left.bind (run row27679Orientation.signs 14 0xa095a0915091a9719571a05197415041a1755493b193914390434031) = box27679_12_gram266_run0 :=
  box27679_12_gram266_run0_eq

private def box27679_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram266_run0 0 0 1 7 (-53218227587014) false).map Grid.toRows)
private def box27679_12_gram266_left : Option (Grid 12) := box27679_12_gram266_leftRows.map Grid.ofRows
private theorem box27679_12_gram266_left_eq : splitChild? row27679Orientation.signs box27679_12_gram266_run0 0 0 1 7 (-53218227587014) false = box27679_12_gram266_left := by decide +kernel

private def box27679_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram266_run0 0 0 1 7 (-53218227587014) true).map Grid.toRows)
private def box27679_12_gram266_right : Option (Grid 12) := box27679_12_gram266_rightRows.map Grid.ofRows
private theorem box27679_12_gram266_right_eq : splitChild? row27679Orientation.signs box27679_12_gram266_run0 0 0 1 7 (-53218227587014) true = box27679_12_gram266_right := by decide +kernel

private def box27679_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram266_left.bind (run row27679Orientation.signs 22 0x84a7a490a395a095a971a4715341a387a187a073a871a397a387a1877094a17495715471974173417041a490))).map Grid.toRows)
private def box27679_12_gram267_run0 : Option (Grid 12) := box27679_12_gram267_run0Rows.map Grid.ofRows
private theorem box27679_12_gram267_run0_eq : (box27679_12_gram266_left.bind (run row27679Orientation.signs 22 0x84a7a490a395a095a971a4715341a387a187a073a871a397a387a1877094a17495715471974173417041a490)) = box27679_12_gram267_run0 := by decide +kernel

private theorem box27679_12_gram267_run : box27679_12_gram266_left.bind (run row27679Orientation.signs 22 0x84a7a490a395a095a971a4715341a387a187a073a871a397a387a1877094a17495715471974173417041a490) = box27679_12_gram267_run0 :=
  box27679_12_gram267_run0_eq

private def box27679_12_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram267_run0 0 0 3 4 (131568708054468) false).map Grid.toRows)
private def box27679_12_gram267_left : Option (Grid 12) := box27679_12_gram267_leftRows.map Grid.ofRows
private theorem box27679_12_gram267_left_eq : splitChild? row27679Orientation.signs box27679_12_gram267_run0 0 0 3 4 (131568708054468) false = box27679_12_gram267_left := by decide +kernel

private def box27679_12_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram267_run0 0 0 3 4 (131568708054468) true).map Grid.toRows)
private def box27679_12_gram267_right : Option (Grid 12) := box27679_12_gram267_rightRows.map Grid.ofRows
private theorem box27679_12_gram267_right_eq : splitChild? row27679Orientation.signs box27679_12_gram267_run0 0 0 3 4 (131568708054468) true = box27679_12_gram267_right := by decide +kernel

private def box27679_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram267_left.bind (run row27679Orientation.signs 32 0x10636043607276816481867186b963b961a5b384a17481939843847184a7a187a69581939843b643957197417031a4909840a087a09564939143904380437341704164314031))).map Grid.toRows)
private def box27679_12_gram268_run0 : Option (Grid 12) := box27679_12_gram268_run0Rows.map Grid.ofRows
private theorem box27679_12_gram268_run0_eq : (box27679_12_gram267_left.bind (run row27679Orientation.signs 32 0x10636043607276816481867186b963b961a5b384a17481939843847184a7a187a69581939843b643957197417031a4909840a087a09564939143904380437341704164314031)) = box27679_12_gram268_run0 := by decide +kernel

private def box27679_12_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram268_run0.bind (run row27679Orientation.signs 3 0x106360436072))).map Grid.toRows)
private def box27679_12_gram268_run32 : Option (Grid 12) := box27679_12_gram268_run32Rows.map Grid.ofRows
private theorem box27679_12_gram268_run32_eq : (box27679_12_gram268_run0.bind (run row27679Orientation.signs 3 0x106360436072)) = box27679_12_gram268_run32 := by decide +kernel

private theorem box27679_12_gram268_run : box27679_12_gram267_left.bind (run row27679Orientation.signs 35 0x10636043607276816481867186b963b961a5b384a17481939843847184a7a187a69581939843b643957197417031a4909840a087a09564939143904380437341704164314031) = box27679_12_gram268_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x10636043607276816481867186b963b961a5b384a17481939843847184a7a187a69581939843b643957197417031a4909840a087a09564939143904380437341704164314031 box27679_12_gram268_run0_eq (box27679_12_gram268_run32_eq)

def box27679_12_gram268 : Tree 12 := .close 35 0x10636043607276816481867186b963b961a5b384a17481939843847184a7a187a69581939843b643957197417031a4909840a087a09564939143904380437341704164314031
private theorem box27679_12_gram268_checked : box27679_12_gram268.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram267_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram268_run (by decide +kernel)

private def box27679_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram267_right.bind (run row27679Orientation.signs 32 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083984380437632a4903270984084a7a395a0958073a0438043a971b57195715471974170315031a490a387a09575a36493a0738073914390437341534170414031))).map Grid.toRows)
private def box27679_12_gram269_run0 : Option (Grid 12) := box27679_12_gram269_run0Rows.map Grid.ofRows
private theorem box27679_12_gram269_run0_eq : (box27679_12_gram267_right.bind (run row27679Orientation.signs 32 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083984380437632a4903270984084a7a395a0958073a0438043a971b57195715471974170315031a490a387a09575a36493a0738073914390437341534170414031)) = box27679_12_gram269_run0 := by decide +kernel

private def box27679_12_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram269_run0.bind (run row27679Orientation.signs 32 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083))).map Grid.toRows)
private def box27679_12_gram269_run32 : Option (Grid 12) := box27679_12_gram269_run32Rows.map Grid.ofRows
private theorem box27679_12_gram269_run32_eq : (box27679_12_gram269_run0.bind (run row27679Orientation.signs 32 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083)) = box27679_12_gram269_run32 := by decide +kernel

private def box27679_12_gram269_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram269_run32.bind (run row27679Orientation.signs 28 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471))).map Grid.toRows)
private def box27679_12_gram269_run64 : Option (Grid 12) := box27679_12_gram269_run64Rows.map Grid.ofRows
private theorem box27679_12_gram269_run64_eq : (box27679_12_gram269_run32.bind (run row27679Orientation.signs 28 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471)) = box27679_12_gram269_run64 := by decide +kernel

private theorem box27679_12_gram269_run : box27679_12_gram267_right.bind (run row27679Orientation.signs 92 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083984380437632a4903270984084a7a395a0958073a0438043a971b57195715471974170315031a490a387a09575a36493a0738073914390437341534170414031) = box27679_12_gram269_run64 :=
  run_from_eq row27679Orientation.signs 32 60 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083984380437632a4903270984084a7a395a0958073a0438043a971b57195715471974170315031a490a387a09575a36493a0738073914390437341534170414031 box27679_12_gram269_run0_eq (run_from_eq row27679Orientation.signs 32 28 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083 box27679_12_gram269_run32_eq (box27679_12_gram269_run64_eq))

def box27679_12_gram269 : Tree 12 := .close 92 0xb084b064804360727681b490649086b960b984a764856175b084b064819398438043607276327681758154819871b67186718571a4716471b490a490327085ba86b9b5a984a761a5b0848193a67398438043a091b781a971a8719871b671a05170515041a49084a76197a187a087b1a5a17475a38193b083984380437632a4903270984084a7a395a0958073a0438043a971b57195715471974170315031a490a387a09575a36493a0738073914390437341534170414031
private theorem box27679_12_gram269_checked : box27679_12_gram269.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram267_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram269_run (by decide +kernel)

def box27679_12_gram267 : Tree 12 := .split 22 0x84a7a490a395a095a971a4715341a387a187a073a871a397a387a1877094a17495715471974173417041a490 3 4 (131568708054468) box27679_12_gram268 box27679_12_gram269
private theorem box27679_12_gram267_checked : box27679_12_gram267.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram266_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram267_run box27679_12_gram267_left_eq box27679_12_gram267_right_eq box27679_12_gram268_checked box27679_12_gram269_checked

private def box27679_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram266_right.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041a490a095a17475a37632a97154715031a4903270a097a395a17475a38073a091b781a97153417031a490a397a387a187a695a8b49571a4715471974173417041))).map Grid.toRows)
private def box27679_12_gram270_run0 : Option (Grid 12) := box27679_12_gram270_run0Rows.map Grid.ofRows
private theorem box27679_12_gram270_run0_eq : (box27679_12_gram266_right.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041a490a095a17475a37632a97154715031a4903270a097a395a17475a38073a091b781a97153417031a490a397a387a187a695a8b49571a4715471974173417041)) = box27679_12_gram270_run0 := by decide +kernel

private def box27679_12_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram270_run0.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041))).map Grid.toRows)
private def box27679_12_gram270_run32 : Option (Grid 12) := box27679_12_gram270_run32Rows.map Grid.ofRows
private theorem box27679_12_gram270_run32_eq : (box27679_12_gram270_run0.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041)) = box27679_12_gram270_run32 := by decide +kernel

private def box27679_12_gram270_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram270_run32.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187))).map Grid.toRows)
private def box27679_12_gram270_run64 : Option (Grid 12) := box27679_12_gram270_run64Rows.map Grid.ofRows
private theorem box27679_12_gram270_run64_eq : (box27679_12_gram270_run32.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187)) = box27679_12_gram270_run64 := by decide +kernel

private def box27679_12_gram270_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram270_run64.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a05170515341))).map Grid.toRows)
private def box27679_12_gram270_run96 : Option (Grid 12) := box27679_12_gram270_run96Rows.map Grid.ofRows
private theorem box27679_12_gram270_run96_eq : (box27679_12_gram270_run64.bind (run row27679Orientation.signs 32 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a05170515341)) = box27679_12_gram270_run96 := by decide +kernel

private def box27679_12_gram270_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram270_run96.bind (run row27679Orientation.signs 14 0x60b990b8b09680b4b084b06460839843804360727681867170518031))).map Grid.toRows)
private def box27679_12_gram270_run128 : Option (Grid 12) := box27679_12_gram270_run128Rows.map Grid.ofRows
private theorem box27679_12_gram270_run128_eq : (box27679_12_gram270_run96.bind (run row27679Orientation.signs 14 0x60b990b8b09680b4b084b06460839843804360727681867170518031)) = box27679_12_gram270_run128 := by decide +kernel

private theorem box27679_12_gram270_run : box27679_12_gram266_right.bind (run row27679Orientation.signs 142 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041a490a095a17475a37632a97154715031a4903270a097a395a17475a38073a091b781a97153417031a490a397a387a187a695a8b49571a4715471974173417041) = box27679_12_gram270_run128 :=
  run_from_eq row27679Orientation.signs 32 110 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041a490a095a17475a37632a97154715031a4903270a097a395a17475a38073a091b781a97153417031a490a397a387a187a695a8b49571a4715471974173417041 box27679_12_gram270_run0_eq (run_from_eq row27679Orientation.signs 32 78 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041 box27679_12_gram270_run32_eq (run_from_eq row27679Orientation.signs 32 46 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187 box27679_12_gram270_run64_eq (run_from_eq row27679Orientation.signs 32 14 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a05170515341 box27679_12_gram270_run96_eq (box27679_12_gram270_run128_eq))))

def box27679_12_gram270 : Tree 12 := .close 142 0x60b990b8b09680b4b084b06460839843804360727681867170518031762121b0b4a0b64086b984a7a087b296b1a564856185b084a17481748193b2739853984380436072768175815481b6718671b5718571a4718471a0517051534150418031b4a092a0a490a94085ba86b9b5a984a7b2a7a18761a5b084a1748174819398539843a091b78175815481a971a871a471a051b490a49085ba84a7a187a087b1a5b084a17481748193508398438043a871a0518031a490984085bab5a984a7a087b695a1748174b0838043a871b571a0515041a49084a75471a0515041a490a095a17475a37632a97154715031a4903270a097a395a17475a38073a091b781a97153417031a490a397a387a187a695a8b49571a4715471974173417041
private theorem box27679_12_gram270_checked : box27679_12_gram270.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram266_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram270_run (by decide +kernel)

def box27679_12_gram266 : Tree 12 := .split 14 0xa095a0915091a9719571a05197415041a1755493b193914390434031 1 7 (-53218227587014) box27679_12_gram267 box27679_12_gram270
private theorem box27679_12_gram266_checked : box27679_12_gram266.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram265_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram266_run box27679_12_gram266_left_eq box27679_12_gram266_right_eq box27679_12_gram267_checked box27679_12_gram270_checked

private def box27679_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram265_right.bind (run row27679Orientation.signs 3 0xb19391439043))).map Grid.toRows)
private def box27679_12_gram271_run0 : Option (Grid 12) := box27679_12_gram271_run0Rows.map Grid.ofRows
private theorem box27679_12_gram271_run0_eq : (box27679_12_gram265_right.bind (run row27679Orientation.signs 3 0xb19391439043)) = box27679_12_gram271_run0 := by decide +kernel

private theorem box27679_12_gram271_run : box27679_12_gram265_right.bind (run row27679Orientation.signs 3 0xb19391439043) = box27679_12_gram271_run0 :=
  box27679_12_gram271_run0_eq

private def box27679_12_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram271_run0 0 0 1 7 (-53218227587014) false).map Grid.toRows)
private def box27679_12_gram271_left : Option (Grid 12) := box27679_12_gram271_leftRows.map Grid.ofRows
private theorem box27679_12_gram271_left_eq : splitChild? row27679Orientation.signs box27679_12_gram271_run0 0 0 1 7 (-53218227587014) false = box27679_12_gram271_left := by decide +kernel

private def box27679_12_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram271_run0 0 0 1 7 (-53218227587014) true).map Grid.toRows)
private def box27679_12_gram271_right : Option (Grid 12) := box27679_12_gram271_rightRows.map Grid.ofRows
private theorem box27679_12_gram271_right_eq : splitChild? row27679Orientation.signs box27679_12_gram271_run0 0 0 1 7 (-53218227587014) true = box27679_12_gram271_right := by decide +kernel

private theorem box27679_12_gram272_run : box27679_12_gram271_left.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram271_left :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram271_left

private def box27679_12_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram271_left 0 0 3 4 (141183589223324) false).map Grid.toRows)
private def box27679_12_gram272_left : Option (Grid 12) := box27679_12_gram272_leftRows.map Grid.ofRows
private theorem box27679_12_gram272_left_eq : splitChild? row27679Orientation.signs box27679_12_gram271_left 0 0 3 4 (141183589223324) false = box27679_12_gram272_left := by decide +kernel

private def box27679_12_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram271_left 0 0 3 4 (141183589223324) true).map Grid.toRows)
private def box27679_12_gram272_right : Option (Grid 12) := box27679_12_gram272_rightRows.map Grid.ofRows
private theorem box27679_12_gram272_right_eq : splitChild? row27679Orientation.signs box27679_12_gram271_left 0 0 3 4 (141183589223324) true = box27679_12_gram272_right := by decide +kernel

private def box27679_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram272_left.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031))).map Grid.toRows)
private def box27679_12_gram273_run0 : Option (Grid 12) := box27679_12_gram273_run0Rows.map Grid.ofRows
private theorem box27679_12_gram273_run0_eq : (box27679_12_gram272_left.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031)) = box27679_12_gram273_run0 := by decide +kernel

private theorem box27679_12_gram273_run : box27679_12_gram272_left.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031) = box27679_12_gram273_run0 :=
  box27679_12_gram273_run0_eq

private def box27679_12_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram273_run0 0 0 1 7 (-57656571937440) false).map Grid.toRows)
private def box27679_12_gram273_left : Option (Grid 12) := box27679_12_gram273_leftRows.map Grid.ofRows
private theorem box27679_12_gram273_left_eq : splitChild? row27679Orientation.signs box27679_12_gram273_run0 0 0 1 7 (-57656571937440) false = box27679_12_gram273_left := by decide +kernel

private def box27679_12_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram273_run0 0 0 1 7 (-57656571937440) true).map Grid.toRows)
private def box27679_12_gram273_right : Option (Grid 12) := box27679_12_gram273_rightRows.map Grid.ofRows
private theorem box27679_12_gram273_right_eq : splitChild? row27679Orientation.signs box27679_12_gram273_run0 0 0 1 7 (-57656571937440) true = box27679_12_gram273_right := by decide +kernel

private def box27679_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram273_left.bind (run row27679Orientation.signs 23 0x907292a6a673a273a6537632a9715341703192a092703270a397a097a387a187a971a87154719741734170417031))).map Grid.toRows)
private def box27679_12_gram274_run0 : Option (Grid 12) := box27679_12_gram274_run0Rows.map Grid.ofRows
private theorem box27679_12_gram274_run0_eq : (box27679_12_gram273_left.bind (run row27679Orientation.signs 23 0x907292a6a673a273a6537632a9715341703192a092703270a397a097a387a187a971a87154719741734170417031)) = box27679_12_gram274_run0 := by decide +kernel

private theorem box27679_12_gram274_run : box27679_12_gram273_left.bind (run row27679Orientation.signs 23 0x907292a6a673a273a6537632a9715341703192a092703270a397a097a387a187a971a87154719741734170417031) = box27679_12_gram274_run0 :=
  box27679_12_gram274_run0_eq

def box27679_12_gram274 : Tree 12 := .close 23 0x907292a6a673a273a6537632a9715341703192a092703270a397a097a387a187a971a87154719741734170417031
private theorem box27679_12_gram274_checked : box27679_12_gram274.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram273_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram274_run (by decide +kernel)

private def box27679_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram273_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031))).map Grid.toRows)
private def box27679_12_gram275_run0 : Option (Grid 12) := box27679_12_gram275_run0Rows.map Grid.ofRows
private theorem box27679_12_gram275_run0_eq : (box27679_12_gram273_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031)) = box27679_12_gram275_run0 := by decide +kernel

private theorem box27679_12_gram275_run : box27679_12_gram273_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031) = box27679_12_gram275_run0 :=
  box27679_12_gram275_run0_eq

def box27679_12_gram275 : Tree 12 := .close 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031
private theorem box27679_12_gram275_checked : box27679_12_gram275.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram273_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram275_run (by decide +kernel)

def box27679_12_gram273 : Tree 12 := .split 9 0xa174a490a09191439043a051734150414031 1 7 (-57656571937440) box27679_12_gram274 box27679_12_gram275
private theorem box27679_12_gram273_checked : box27679_12_gram273.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram272_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram273_run box27679_12_gram273_left_eq box27679_12_gram273_right_eq box27679_12_gram274_checked box27679_12_gram275_checked

private def box27679_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram272_right.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031))).map Grid.toRows)
private def box27679_12_gram276_run0 : Option (Grid 12) := box27679_12_gram276_run0Rows.map Grid.ofRows
private theorem box27679_12_gram276_run0_eq : (box27679_12_gram272_right.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031)) = box27679_12_gram276_run0 := by decide +kernel

private theorem box27679_12_gram276_run : box27679_12_gram272_right.bind (run row27679Orientation.signs 9 0xa174a490a09191439043a051734150414031) = box27679_12_gram276_run0 :=
  box27679_12_gram276_run0_eq

private def box27679_12_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram276_run0 0 0 1 7 (-57656571937440) false).map Grid.toRows)
private def box27679_12_gram276_left : Option (Grid 12) := box27679_12_gram276_leftRows.map Grid.ofRows
private theorem box27679_12_gram276_left_eq : splitChild? row27679Orientation.signs box27679_12_gram276_run0 0 0 1 7 (-57656571937440) false = box27679_12_gram276_left := by decide +kernel

private def box27679_12_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram276_run0 0 0 1 7 (-57656571937440) true).map Grid.toRows)
private def box27679_12_gram276_right : Option (Grid 12) := box27679_12_gram276_rightRows.map Grid.ofRows
private theorem box27679_12_gram276_right_eq : splitChild? row27679Orientation.signs box27679_12_gram276_run0 0 0 1 7 (-57656571937440) true = box27679_12_gram276_right := by decide +kernel

private def box27679_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram276_left.bind (run row27679Orientation.signs 22 0x972092a6a673a273a6537632a971534192a092703270a397a097a387a187a087a87154719741734170417031))).map Grid.toRows)
private def box27679_12_gram277_run0 : Option (Grid 12) := box27679_12_gram277_run0Rows.map Grid.ofRows
private theorem box27679_12_gram277_run0_eq : (box27679_12_gram276_left.bind (run row27679Orientation.signs 22 0x972092a6a673a273a6537632a971534192a092703270a397a097a387a187a087a87154719741734170417031)) = box27679_12_gram277_run0 := by decide +kernel

private theorem box27679_12_gram277_run : box27679_12_gram276_left.bind (run row27679Orientation.signs 22 0x972092a6a673a273a6537632a971534192a092703270a397a097a387a187a087a87154719741734170417031) = box27679_12_gram277_run0 :=
  box27679_12_gram277_run0_eq

def box27679_12_gram277 : Tree 12 := .close 22 0x972092a6a673a273a6537632a971534192a092703270a397a097a387a187a087a87154719741734170417031
private theorem box27679_12_gram277_checked : box27679_12_gram277.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram276_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram277_run (by decide +kernel)

private def box27679_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram276_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031))).map Grid.toRows)
private def box27679_12_gram278_run0 : Option (Grid 12) := box27679_12_gram278_run0Rows.map Grid.ofRows
private theorem box27679_12_gram278_run0_eq : (box27679_12_gram276_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031)) = box27679_12_gram278_run0 := by decide +kernel

private theorem box27679_12_gram278_run : box27679_12_gram276_right.bind (run row27679Orientation.signs 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031) = box27679_12_gram278_run0 :=
  box27679_12_gram278_run0_eq

def box27679_12_gram278 : Tree 12 := .close 21 0x312032a9219792a6a365a673a273a6537632a97153413270a397a387a187a87154719741734170417031
private theorem box27679_12_gram278_checked : box27679_12_gram278.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram276_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram278_run (by decide +kernel)

def box27679_12_gram276 : Tree 12 := .split 9 0xa174a490a09191439043a051734150414031 1 7 (-57656571937440) box27679_12_gram277 box27679_12_gram278
private theorem box27679_12_gram276_checked : box27679_12_gram276.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram272_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram276_run box27679_12_gram276_left_eq box27679_12_gram276_right_eq box27679_12_gram277_checked box27679_12_gram278_checked

def box27679_12_gram272 : Tree 12 := .split 0 0x0 3 4 (141183589223324) box27679_12_gram273 box27679_12_gram276
private theorem box27679_12_gram272_checked : box27679_12_gram272.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram271_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram272_run box27679_12_gram272_left_eq box27679_12_gram272_right_eq box27679_12_gram273_checked box27679_12_gram276_checked

private def box27679_12_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram271_right.bind (run row27679Orientation.signs 32 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871a49085ba84a7a395a095a1748174a971a871b571a49084a7a095a17475a3a3415031a490a097a091b781a97153417031a187a8b4a1749571a471547197417341))).map Grid.toRows)
private def box27679_12_gram279_run0 : Option (Grid 12) := box27679_12_gram279_run0Rows.map Grid.ofRows
private theorem box27679_12_gram279_run0_eq : (box27679_12_gram271_right.bind (run row27679Orientation.signs 32 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871a49085ba84a7a395a095a1748174a971a871b571a49084a7a095a17475a3a3415031a490a097a091b781a97153417031a187a8b4a1749571a471547197417341)) = box27679_12_gram279_run0 := by decide +kernel

private def box27679_12_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram279_run0.bind (run row27679Orientation.signs 32 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871))).map Grid.toRows)
private def box27679_12_gram279_run32 : Option (Grid 12) := box27679_12_gram279_run32Rows.map Grid.ofRows
private theorem box27679_12_gram279_run32_eq : (box27679_12_gram279_run0.bind (run row27679Orientation.signs 32 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871)) = box27679_12_gram279_run32 := by decide +kernel

private def box27679_12_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram279_run32.bind (run row27679Orientation.signs 14 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7))).map Grid.toRows)
private def box27679_12_gram279_run64 : Option (Grid 12) := box27679_12_gram279_run64Rows.map Grid.ofRows
private theorem box27679_12_gram279_run64_eq : (box27679_12_gram279_run32.bind (run row27679Orientation.signs 14 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7)) = box27679_12_gram279_run64 := by decide +kernel

private theorem box27679_12_gram279_run : box27679_12_gram271_right.bind (run row27679Orientation.signs 78 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871a49085ba84a7a395a095a1748174a971a871b571a49084a7a095a17475a3a3415031a490a097a091b781a97153417031a187a8b4a1749571a471547197417341) = box27679_12_gram279_run64 :=
  run_from_eq row27679Orientation.signs 32 46 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871a49085ba84a7a395a095a1748174a971a871b571a49084a7a095a17475a3a3415031a490a097a091b781a97153417031a187a8b4a1749571a471547197417341 box27679_12_gram279_run0_eq (run_from_eq row27679Orientation.signs 32 14 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871 box27679_12_gram279_run32_eq (box27679_12_gram279_run64_eq))

private def box27679_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram279_run64 0 0 3 4 (141183589223324) false).map Grid.toRows)
private def box27679_12_gram279_left : Option (Grid 12) := box27679_12_gram279_leftRows.map Grid.ofRows
private theorem box27679_12_gram279_left_eq : splitChild? row27679Orientation.signs box27679_12_gram279_run64 0 0 3 4 (141183589223324) false = box27679_12_gram279_left := by decide +kernel

private def box27679_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram279_run64 0 0 3 4 (141183589223324) true).map Grid.toRows)
private def box27679_12_gram279_right : Option (Grid 12) := box27679_12_gram279_rightRows.map Grid.ofRows
private theorem box27679_12_gram279_right_eq : splitChild? row27679Orientation.signs box27679_12_gram279_run64 0 0 3 4 (141183589223324) true = box27679_12_gram279_right := by decide +kernel

private def box27679_12_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram279_left.bind (run row27679Orientation.signs 32 0x7062768186b960b9b0848193985398438043b6718031984085bab5a984a761a58174a67380437632a490327084a7a395a095a091a971b5719571974170417031a49091439043a051734150414031))).map Grid.toRows)
private def box27679_12_gram280_run0 : Option (Grid 12) := box27679_12_gram280_run0Rows.map Grid.ofRows
private theorem box27679_12_gram280_run0_eq : (box27679_12_gram279_left.bind (run row27679Orientation.signs 32 0x7062768186b960b9b0848193985398438043b6718031984085bab5a984a761a58174a67380437632a490327084a7a395a095a091a971b5719571974170417031a49091439043a051734150414031)) = box27679_12_gram280_run0 := by decide +kernel

private def box27679_12_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram280_run0.bind (run row27679Orientation.signs 7 0x7062768186b960b9b08481939853))).map Grid.toRows)
private def box27679_12_gram280_run32 : Option (Grid 12) := box27679_12_gram280_run32Rows.map Grid.ofRows
private theorem box27679_12_gram280_run32_eq : (box27679_12_gram280_run0.bind (run row27679Orientation.signs 7 0x7062768186b960b9b08481939853)) = box27679_12_gram280_run32 := by decide +kernel

private theorem box27679_12_gram280_run : box27679_12_gram279_left.bind (run row27679Orientation.signs 39 0x7062768186b960b9b0848193985398438043b6718031984085bab5a984a761a58174a67380437632a490327084a7a395a095a091a971b5719571974170417031a49091439043a051734150414031) = box27679_12_gram280_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x7062768186b960b9b0848193985398438043b6718031984085bab5a984a761a58174a67380437632a490327084a7a395a095a091a971b5719571974170417031a49091439043a051734150414031 box27679_12_gram280_run0_eq (box27679_12_gram280_run32_eq)

def box27679_12_gram280 : Tree 12 := .close 39 0x7062768186b960b9b0848193985398438043b6718031984085bab5a984a761a58174a67380437632a490327084a7a395a095a091a971b5719571974170417031a49091439043a051734150414031
private theorem box27679_12_gram280_checked : box27679_12_gram280.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram279_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram280_run (by decide +kernel)

private def box27679_12_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram279_right.bind (run row27679Orientation.signs 32 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a673617376537632a091b781a971957197415031b490a490327084a7a087b1a5b384b084a17475a3b193b083807391439043b571a051a34173415341704150414031a490))).map Grid.toRows)
private def box27679_12_gram281_run0 : Option (Grid 12) := box27679_12_gram281_run0Rows.map Grid.ofRows
private theorem box27679_12_gram281_run0_eq : (box27679_12_gram279_right.bind (run row27679Orientation.signs 32 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a673617376537632a091b781a971957197415031b490a490327084a7a087b1a5b384b084a17475a3b193b083807391439043b571a051a34173415341704150414031a490)) = box27679_12_gram281_run0 := by decide +kernel

private def box27679_12_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram281_run0.bind (run row27679Orientation.signs 32 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a6736173))).map Grid.toRows)
private def box27679_12_gram281_run32 : Option (Grid 12) := box27679_12_gram281_run32Rows.map Grid.ofRows
private theorem box27679_12_gram281_run32_eq : (box27679_12_gram281_run0.bind (run row27679Orientation.signs 32 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a6736173)) = box27679_12_gram281_run32 := by decide +kernel

private def box27679_12_gram281_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram281_run32.bind (run row27679Orientation.signs 6 0x7062768160b961a586b4b084))).map Grid.toRows)
private def box27679_12_gram281_run64 : Option (Grid 12) := box27679_12_gram281_run64Rows.map Grid.ofRows
private theorem box27679_12_gram281_run64_eq : (box27679_12_gram281_run32.bind (run row27679Orientation.signs 6 0x7062768160b961a586b4b084)) = box27679_12_gram281_run64 := by decide +kernel

private theorem box27679_12_gram281_run : box27679_12_gram279_right.bind (run row27679Orientation.signs 70 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a673617376537632a091b781a971957197415031b490a490327084a7a087b1a5b384b084a17475a3b193b083807391439043b571a051a34173415341704150414031a490) = box27679_12_gram281_run64 :=
  run_from_eq row27679Orientation.signs 32 38 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a673617376537632a091b781a971957197415031b490a490327084a7a087b1a5b384b084a17475a3b193b083807391439043b571a051a34173415341704150414031a490 box27679_12_gram281_run0_eq (run_from_eq row27679Orientation.signs 32 6 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a6736173 box27679_12_gram281_run32_eq (box27679_12_gram281_run64_eq))

def box27679_12_gram281 : Tree 12 := .close 70 0x7062768160b961a586b4b0848174a673a341b690b490a4906490762060b984a7b096b084a174b0646072b6718671a4716471a051b490a49060b950a984a761a5a095b084a174b673a673617376537632a091b781a971957197415031b490a490327084a7a087b1a5b384b084a17475a3b193b083807391439043b571a051a34173415341704150414031a490
private theorem box27679_12_gram281_checked : box27679_12_gram281.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram279_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram281_run (by decide +kernel)

def box27679_12_gram279 : Tree 12 := .split 78 0x84a7a174a471a0515041a490a174b7815481a0515041a49085ba84a7a17475a35481a871a0515041a49085baa3b884a7b1a5a17481745481a871a051a49085ba84a7a174a0515041a4905481a871a051504185baa17481745481a871a49085ba84a7a395a095a1748174a971a871b571a49084a7a095a17475a3a3415031a490a097a091b781a97153417031a187a8b4a1749571a471547197417341 3 4 (141183589223324) box27679_12_gram280 box27679_12_gram281
private theorem box27679_12_gram279_checked : box27679_12_gram279.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram271_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram279_run box27679_12_gram279_left_eq box27679_12_gram279_right_eq box27679_12_gram280_checked box27679_12_gram281_checked

def box27679_12_gram271 : Tree 12 := .split 3 0xb19391439043 1 7 (-53218227587014) box27679_12_gram272 box27679_12_gram279
private theorem box27679_12_gram271_checked : box27679_12_gram271.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram265_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram271_run box27679_12_gram271_left_eq box27679_12_gram271_right_eq box27679_12_gram272_checked box27679_12_gram279_checked

def box27679_12_gram265 : Tree 12 := .split 1 0xa187 3 4 (136376148638896) box27679_12_gram266 box27679_12_gram271
theorem box27679_12_gram265_checked : box27679_12_gram265.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram264_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram265_run box27679_12_gram265_left_eq box27679_12_gram265_right_eq box27679_12_gram266_checked box27679_12_gram271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
