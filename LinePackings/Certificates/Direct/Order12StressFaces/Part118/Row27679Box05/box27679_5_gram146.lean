module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram78_right.bind (run row27679Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27679_5_gram146_run0 : Option (Grid 12) := box27679_5_gram146_run0Rows.map Grid.ofRows
private theorem box27679_5_gram146_run0_eq : (box27679_5_gram78_right.bind (run row27679Orientation.signs 1 0x9140)) = box27679_5_gram146_run0 := by decide +kernel

private theorem box27679_5_gram146_run : box27679_5_gram78_right.bind (run row27679Orientation.signs 1 0x9140) = box27679_5_gram146_run0 :=
  box27679_5_gram146_run0_eq

private def box27679_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram146_run0 0 0 3 4 (164274934550326) false).map Grid.toRows)
private def box27679_5_gram146_left : Option (Grid 12) := box27679_5_gram146_leftRows.map Grid.ofRows
private theorem box27679_5_gram146_left_eq : splitChild? row27679Orientation.signs box27679_5_gram146_run0 0 0 3 4 (164274934550326) false = box27679_5_gram146_left := by decide +kernel

private def box27679_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram146_run0 0 0 3 4 (164274934550326) true).map Grid.toRows)
private def box27679_5_gram146_right : Option (Grid 12) := box27679_5_gram146_rightRows.map Grid.ofRows
private theorem box27679_5_gram146_right_eq : splitChild? row27679Orientation.signs box27679_5_gram146_run0 0 0 3 4 (164274934550326) true = box27679_5_gram146_right := by decide +kernel

private def box27679_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram146_left.bind (run row27679Orientation.signs 4 0xb184b19391434031))).map Grid.toRows)
private def box27679_5_gram147_run0 : Option (Grid 12) := box27679_5_gram147_run0Rows.map Grid.ofRows
private theorem box27679_5_gram147_run0_eq : (box27679_5_gram146_left.bind (run row27679Orientation.signs 4 0xb184b19391434031)) = box27679_5_gram147_run0 := by decide +kernel

private theorem box27679_5_gram147_run : box27679_5_gram146_left.bind (run row27679Orientation.signs 4 0xb184b19391434031) = box27679_5_gram147_run0 :=
  box27679_5_gram147_run0_eq

private def box27679_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram147_run0 0 0 1 7 (-39408309462278) false).map Grid.toRows)
private def box27679_5_gram147_left : Option (Grid 12) := box27679_5_gram147_leftRows.map Grid.ofRows
private theorem box27679_5_gram147_left_eq : splitChild? row27679Orientation.signs box27679_5_gram147_run0 0 0 1 7 (-39408309462278) false = box27679_5_gram147_left := by decide +kernel

private def box27679_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram147_run0 0 0 1 7 (-39408309462278) true).map Grid.toRows)
private def box27679_5_gram147_right : Option (Grid 12) := box27679_5_gram147_rightRows.map Grid.ofRows
private theorem box27679_5_gram147_right_eq : splitChild? row27679Orientation.signs box27679_5_gram147_run0 0 0 1 7 (-39408309462278) true = box27679_5_gram147_right := by decide +kernel

private theorem box27679_5_gram148_run : box27679_5_gram147_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram147_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram147_left

private def box27679_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram147_left 0 0 3 4 (144764173662474) false).map Grid.toRows)
private def box27679_5_gram148_left : Option (Grid 12) := box27679_5_gram148_leftRows.map Grid.ofRows
private theorem box27679_5_gram148_left_eq : splitChild? row27679Orientation.signs box27679_5_gram147_left 0 0 3 4 (144764173662474) false = box27679_5_gram148_left := by decide +kernel

private def box27679_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram147_left 0 0 3 4 (144764173662474) true).map Grid.toRows)
private def box27679_5_gram148_right : Option (Grid 12) := box27679_5_gram148_rightRows.map Grid.ofRows
private theorem box27679_5_gram148_right_eq : splitChild? row27679Orientation.signs box27679_5_gram147_left 0 0 3 4 (144764173662474) true = box27679_5_gram148_right := by decide +kernel

private def box27679_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram148_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_5_gram149_run0 : Option (Grid 12) := box27679_5_gram149_run0Rows.map Grid.ofRows
private theorem box27679_5_gram149_run0_eq : (box27679_5_gram148_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_5_gram149_run0 := by decide +kernel

private theorem box27679_5_gram149_run : box27679_5_gram148_left.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_5_gram149_run0 :=
  box27679_5_gram149_run0_eq

private def box27679_5_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram149_run0 0 0 1 7 (-49620687074574) false).map Grid.toRows)
private def box27679_5_gram149_left : Option (Grid 12) := box27679_5_gram149_leftRows.map Grid.ofRows
private theorem box27679_5_gram149_left_eq : splitChild? row27679Orientation.signs box27679_5_gram149_run0 0 0 1 7 (-49620687074574) false = box27679_5_gram149_left := by decide +kernel

private def box27679_5_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram149_run0 0 0 1 7 (-49620687074574) true).map Grid.toRows)
private def box27679_5_gram149_right : Option (Grid 12) := box27679_5_gram149_rightRows.map Grid.ofRows
private theorem box27679_5_gram149_right_eq : splitChild? row27679Orientation.signs box27679_5_gram149_run0 0 0 1 7 (-49620687074574) true = box27679_5_gram149_right := by decide +kernel

private def box27679_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram149_left.bind (run row27679Orientation.signs 2 0x54719741))).map Grid.toRows)
private def box27679_5_gram150_run0 : Option (Grid 12) := box27679_5_gram150_run0Rows.map Grid.ofRows
private theorem box27679_5_gram150_run0_eq : (box27679_5_gram149_left.bind (run row27679Orientation.signs 2 0x54719741)) = box27679_5_gram150_run0 := by decide +kernel

private theorem box27679_5_gram150_run : box27679_5_gram149_left.bind (run row27679Orientation.signs 2 0x54719741) = box27679_5_gram150_run0 :=
  box27679_5_gram150_run0_eq

private def box27679_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram150_run0 0 0 3 4 (135008793218548) false).map Grid.toRows)
private def box27679_5_gram150_left : Option (Grid 12) := box27679_5_gram150_leftRows.map Grid.ofRows
private theorem box27679_5_gram150_left_eq : splitChild? row27679Orientation.signs box27679_5_gram150_run0 0 0 3 4 (135008793218548) false = box27679_5_gram150_left := by decide +kernel

private def box27679_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram150_run0 0 0 3 4 (135008793218548) true).map Grid.toRows)
private def box27679_5_gram150_right : Option (Grid 12) := box27679_5_gram150_rightRows.map Grid.ofRows
private theorem box27679_5_gram150_right_eq : splitChild? row27679Orientation.signs box27679_5_gram150_run0 0 0 3 4 (135008793218548) true = box27679_5_gram150_right := by decide +kernel

private def box27679_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram150_left.bind (run row27679Orientation.signs 32 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a175617575a386727632b571a371a490327098407620a397a097a087a17575a3a97380436043607297417031a397a3878073756398439143614390437341704164314031))).map Grid.toRows)
private def box27679_5_gram151_run0 : Option (Grid 12) := box27679_5_gram151_run0Rows.map Grid.ofRows
private theorem box27679_5_gram151_run0_eq : (box27679_5_gram150_left.bind (run row27679Orientation.signs 32 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a175617575a386727632b571a371a490327098407620a397a097a087a17575a3a97380436043607297417031a397a3878073756398439143614390437341704164314031)) = box27679_5_gram151_run0 := by decide +kernel

private def box27679_5_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram151_run0.bind (run row27679Orientation.signs 32 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a1756175))).map Grid.toRows)
private def box27679_5_gram151_run32 : Option (Grid 12) := box27679_5_gram151_run32Rows.map Grid.ofRows
private theorem box27679_5_gram151_run32_eq : (box27679_5_gram151_run0.bind (run row27679Orientation.signs 32 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a1756175)) = box27679_5_gram151_run32 := by decide +kernel

private theorem box27679_5_gram151_run : box27679_5_gram150_left.bind (run row27679Orientation.signs 64 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a175617575a386727632b571a371a490327098407620a397a097a087a17575a3a97380436043607297417031a397a3878073756398439143614390437341704164314031) = box27679_5_gram151_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a175617575a386727632b571a371a490327098407620a397a097a087a17575a3a97380436043607297417031a397a3878073756398439143614390437341704164314031 box27679_5_gram151_run0_eq (box27679_5_gram151_run32_eq)

def box27679_5_gram151 : Tree 12 := .close 64 0x10636072768186b960a9a08761858193a67386739853a653865398438043984085ba86b984a7a387a871b671b5719571a8b7b78186718571a471b1a5a175617575a386727632b571a371a490327098407620a397a097a087a17575a3a97380436043607297417031a397a3878073756398439143614390437341704164314031
private theorem box27679_5_gram151_checked : box27679_5_gram151.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram150_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram151_run (by decide +kernel)

private def box27679_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram150_right.bind (run row27679Orientation.signs 32 0x3120219792a632a69276a36576a3a673a653a9715341a387a187a365a673a86386715471a37186b9a175617575a3b6737563a653763232709840a397974170417031a387865376539843914361438043734153414031))).map Grid.toRows)
private def box27679_5_gram152_run0 : Option (Grid 12) := box27679_5_gram152_run0Rows.map Grid.ofRows
private theorem box27679_5_gram152_run0_eq : (box27679_5_gram150_right.bind (run row27679Orientation.signs 32 0x3120219792a632a69276a36576a3a673a653a9715341a387a187a365a673a86386715471a37186b9a175617575a3b6737563a653763232709840a397974170417031a387865376539843914361438043734153414031)) = box27679_5_gram152_run0 := by decide +kernel

private def box27679_5_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram152_run0.bind (run row27679Orientation.signs 11 0x3120219792a632a69276a36576a3a673a653a9715341))).map Grid.toRows)
private def box27679_5_gram152_run32 : Option (Grid 12) := box27679_5_gram152_run32Rows.map Grid.ofRows
private theorem box27679_5_gram152_run32_eq : (box27679_5_gram152_run0.bind (run row27679Orientation.signs 11 0x3120219792a632a69276a36576a3a673a653a9715341)) = box27679_5_gram152_run32 := by decide +kernel

private theorem box27679_5_gram152_run : box27679_5_gram150_right.bind (run row27679Orientation.signs 43 0x3120219792a632a69276a36576a3a673a653a9715341a387a187a365a673a86386715471a37186b9a175617575a3b6737563a653763232709840a397974170417031a387865376539843914361438043734153414031) = box27679_5_gram152_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x3120219792a632a69276a36576a3a673a653a9715341a387a187a365a673a86386715471a37186b9a175617575a3b6737563a653763232709840a397974170417031a387865376539843914361438043734153414031 box27679_5_gram152_run0_eq (box27679_5_gram152_run32_eq)

def box27679_5_gram152 : Tree 12 := .close 43 0x3120219792a632a69276a36576a3a673a653a9715341a387a187a365a673a86386715471a37186b9a175617575a3b6737563a653763232709840a397974170417031a387865376539843914361438043734153414031
private theorem box27679_5_gram152_checked : box27679_5_gram152.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram150_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram152_run (by decide +kernel)

def box27679_5_gram150 : Tree 12 := .split 2 0x54719741 3 4 (135008793218548) box27679_5_gram151 box27679_5_gram152
private theorem box27679_5_gram150_checked : box27679_5_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram149_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram150_run box27679_5_gram150_left_eq box27679_5_gram150_right_eq box27679_5_gram151_checked box27679_5_gram152_checked

private def box27679_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram149_right.bind (run row27679Orientation.signs 32 0x6430641060a9a096a6536072a051705150417031a940a38773857653758154818571a47185baa091a871b571a187a175a07475a3b19375a1b781a871854153417031a8b7a397a387a187a175a8b4b384b1747563b781a4718471547197417341))).map Grid.toRows)
private def box27679_5_gram153_run0 : Option (Grid 12) := box27679_5_gram153_run0Rows.map Grid.ofRows
private theorem box27679_5_gram153_run0_eq : (box27679_5_gram149_right.bind (run row27679Orientation.signs 32 0x6430641060a9a096a6536072a051705150417031a940a38773857653758154818571a47185baa091a871b571a187a175a07475a3b19375a1b781a871854153417031a8b7a397a387a187a175a8b4b384b1747563b781a4718471547197417341)) = box27679_5_gram153_run0 := by decide +kernel

private def box27679_5_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram153_run0.bind (run row27679Orientation.signs 16 0x6430641060a9a096a6536072a051705150417031a940a3877385765375815481))).map Grid.toRows)
private def box27679_5_gram153_run32 : Option (Grid 12) := box27679_5_gram153_run32Rows.map Grid.ofRows
private theorem box27679_5_gram153_run32_eq : (box27679_5_gram153_run0.bind (run row27679Orientation.signs 16 0x6430641060a9a096a6536072a051705150417031a940a3877385765375815481)) = box27679_5_gram153_run32 := by decide +kernel

private theorem box27679_5_gram153_run : box27679_5_gram149_right.bind (run row27679Orientation.signs 48 0x6430641060a9a096a6536072a051705150417031a940a38773857653758154818571a47185baa091a871b571a187a175a07475a3b19375a1b781a871854153417031a8b7a397a387a187a175a8b4b384b1747563b781a4718471547197417341) = box27679_5_gram153_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x6430641060a9a096a6536072a051705150417031a940a38773857653758154818571a47185baa091a871b571a187a175a07475a3b19375a1b781a871854153417031a8b7a397a387a187a175a8b4b384b1747563b781a4718471547197417341 box27679_5_gram153_run0_eq (box27679_5_gram153_run32_eq)

def box27679_5_gram153 : Tree 12 := .close 48 0x6430641060a9a096a6536072a051705150417031a940a38773857653758154818571a47185baa091a871b571a187a175a07475a3b19375a1b781a871854153417031a8b7a397a387a187a175a8b4b384b1747563b781a4718471547197417341
private theorem box27679_5_gram153_checked : box27679_5_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram149_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram153_run (by decide +kernel)

def box27679_5_gram149 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-49620687074574) box27679_5_gram150 box27679_5_gram153
private theorem box27679_5_gram149_checked : box27679_5_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram148_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram149_run box27679_5_gram149_left_eq box27679_5_gram149_right_eq box27679_5_gram150_checked box27679_5_gram153_checked

private def box27679_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram148_right.bind (run row27679Orientation.signs 9 0xa8b7b781b7419140b1937653914373414031))).map Grid.toRows)
private def box27679_5_gram154_run0 : Option (Grid 12) := box27679_5_gram154_run0Rows.map Grid.ofRows
private theorem box27679_5_gram154_run0_eq : (box27679_5_gram148_right.bind (run row27679Orientation.signs 9 0xa8b7b781b7419140b1937653914373414031)) = box27679_5_gram154_run0 := by decide +kernel

private theorem box27679_5_gram154_run : box27679_5_gram148_right.bind (run row27679Orientation.signs 9 0xa8b7b781b7419140b1937653914373414031) = box27679_5_gram154_run0 :=
  box27679_5_gram154_run0_eq

private def box27679_5_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram154_run0 0 0 1 7 (-49620687074574) false).map Grid.toRows)
private def box27679_5_gram154_left : Option (Grid 12) := box27679_5_gram154_leftRows.map Grid.ofRows
private theorem box27679_5_gram154_left_eq : splitChild? row27679Orientation.signs box27679_5_gram154_run0 0 0 1 7 (-49620687074574) false = box27679_5_gram154_left := by decide +kernel

private def box27679_5_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram154_run0 0 0 1 7 (-49620687074574) true).map Grid.toRows)
private def box27679_5_gram154_right : Option (Grid 12) := box27679_5_gram154_rightRows.map Grid.ofRows
private theorem box27679_5_gram154_right_eq : splitChild? row27679Orientation.signs box27679_5_gram154_run0 0 0 1 7 (-49620687074574) true = box27679_5_gram154_right := by decide +kernel

private def box27679_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram154_left.bind (run row27679Orientation.signs 7 0x53413270a1875471974173417031))).map Grid.toRows)
private def box27679_5_gram155_run0 : Option (Grid 12) := box27679_5_gram155_run0Rows.map Grid.ofRows
private theorem box27679_5_gram155_run0_eq : (box27679_5_gram154_left.bind (run row27679Orientation.signs 7 0x53413270a1875471974173417031)) = box27679_5_gram155_run0 := by decide +kernel

private theorem box27679_5_gram155_run : box27679_5_gram154_left.bind (run row27679Orientation.signs 7 0x53413270a1875471974173417031) = box27679_5_gram155_run0 :=
  box27679_5_gram155_run0_eq

private def box27679_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram155_run0 0 0 3 4 (154519554106400) false).map Grid.toRows)
private def box27679_5_gram155_left : Option (Grid 12) := box27679_5_gram155_leftRows.map Grid.ofRows
private theorem box27679_5_gram155_left_eq : splitChild? row27679Orientation.signs box27679_5_gram155_run0 0 0 3 4 (154519554106400) false = box27679_5_gram155_left := by decide +kernel

private def box27679_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram155_run0 0 0 3 4 (154519554106400) true).map Grid.toRows)
private def box27679_5_gram155_right : Option (Grid 12) := box27679_5_gram155_rightRows.map Grid.ofRows
private theorem box27679_5_gram155_right_eq : splitChild? row27679Orientation.signs box27679_5_gram155_run0 0 0 3 4 (154519554106400) true = box27679_5_gram155_right := by decide +kernel

private def box27679_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram155_left.bind (run row27679Orientation.signs 20 0xa17575a375637632a37153717341a18771a5a17575a3756376323270a397a3877341534170414031))).map Grid.toRows)
private def box27679_5_gram156_run0 : Option (Grid 12) := box27679_5_gram156_run0Rows.map Grid.ofRows
private theorem box27679_5_gram156_run0_eq : (box27679_5_gram155_left.bind (run row27679Orientation.signs 20 0xa17575a375637632a37153717341a18771a5a17575a3756376323270a397a3877341534170414031)) = box27679_5_gram156_run0 := by decide +kernel

private theorem box27679_5_gram156_run : box27679_5_gram155_left.bind (run row27679Orientation.signs 20 0xa17575a375637632a37153717341a18771a5a17575a3756376323270a397a3877341534170414031) = box27679_5_gram156_run0 :=
  box27679_5_gram156_run0_eq

def box27679_5_gram156 : Tree 12 := .close 20 0xa17575a375637632a37153717341a18771a5a17575a3756376323270a397a3877341534170414031
private theorem box27679_5_gram156_checked : box27679_5_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram155_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram156_run (by decide +kernel)

private def box27679_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram155_right.bind (run row27679Orientation.signs 24 0xa165a67361737632a371a34173413210a18771a5a175217375637632a471534132702130321054932173734170414031))).map Grid.toRows)
private def box27679_5_gram157_run0 : Option (Grid 12) := box27679_5_gram157_run0Rows.map Grid.ofRows
private theorem box27679_5_gram157_run0_eq : (box27679_5_gram155_right.bind (run row27679Orientation.signs 24 0xa165a67361737632a371a34173413210a18771a5a175217375637632a471534132702130321054932173734170414031)) = box27679_5_gram157_run0 := by decide +kernel

private theorem box27679_5_gram157_run : box27679_5_gram155_right.bind (run row27679Orientation.signs 24 0xa165a67361737632a371a34173413210a18771a5a175217375637632a471534132702130321054932173734170414031) = box27679_5_gram157_run0 :=
  box27679_5_gram157_run0_eq

def box27679_5_gram157 : Tree 12 := .close 24 0xa165a67361737632a371a34173413210a18771a5a175217375637632a471534132702130321054932173734170414031
private theorem box27679_5_gram157_checked : box27679_5_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram155_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram157_run (by decide +kernel)

def box27679_5_gram155 : Tree 12 := .split 7 0x53413270a1875471974173417031 3 4 (154519554106400) box27679_5_gram156 box27679_5_gram157
private theorem box27679_5_gram155_checked : box27679_5_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram154_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram155_run box27679_5_gram155_left_eq box27679_5_gram155_right_eq box27679_5_gram156_checked box27679_5_gram157_checked

private def box27679_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram154_right.bind (run row27679Orientation.signs 17 0x71a5a1757563763253413210a1875493217353413270a8b7b7815471734170417031))).map Grid.toRows)
private def box27679_5_gram158_run0 : Option (Grid 12) := box27679_5_gram158_run0Rows.map Grid.ofRows
private theorem box27679_5_gram158_run0_eq : (box27679_5_gram154_right.bind (run row27679Orientation.signs 17 0x71a5a1757563763253413210a1875493217353413270a8b7b7815471734170417031)) = box27679_5_gram158_run0 := by decide +kernel

private theorem box27679_5_gram158_run : box27679_5_gram154_right.bind (run row27679Orientation.signs 17 0x71a5a1757563763253413210a1875493217353413270a8b7b7815471734170417031) = box27679_5_gram158_run0 :=
  box27679_5_gram158_run0_eq

def box27679_5_gram158 : Tree 12 := .close 17 0x71a5a1757563763253413210a1875493217353413270a8b7b7815471734170417031
private theorem box27679_5_gram158_checked : box27679_5_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram154_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram158_run (by decide +kernel)

def box27679_5_gram154 : Tree 12 := .split 9 0xa8b7b781b7419140b1937653914373414031 1 7 (-49620687074574) box27679_5_gram155 box27679_5_gram158
private theorem box27679_5_gram154_checked : box27679_5_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram148_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram154_run box27679_5_gram154_left_eq box27679_5_gram154_right_eq box27679_5_gram155_checked box27679_5_gram158_checked

def box27679_5_gram148 : Tree 12 := .split 0 0x0 3 4 (144764173662474) box27679_5_gram149 box27679_5_gram154
private theorem box27679_5_gram148_checked : box27679_5_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram147_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram148_run box27679_5_gram148_left_eq box27679_5_gram148_right_eq box27679_5_gram149_checked box27679_5_gram154_checked

private def box27679_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram147_right.bind (run row27679Orientation.signs 32 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471a051a041504185baa175b573a65375a154a15031a3b8a8b7a487a187b384b781a871a47184715341a8b7a187a8b4b174a1748174b781a4715471b74197417341))).map Grid.toRows)
private def box27679_5_gram159_run0 : Option (Grid 12) := box27679_5_gram159_run0Rows.map Grid.ofRows
private theorem box27679_5_gram159_run0_eq : (box27679_5_gram147_right.bind (run row27679Orientation.signs 32 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471a051a041504185baa175b573a65375a154a15031a3b8a8b7a487a187b384b781a871a47184715341a8b7a187a8b4b174a1748174b781a4715471b74197417341)) = box27679_5_gram159_run0 := by decide +kernel

private def box27679_5_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram159_run0.bind (run row27679Orientation.signs 26 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471))).map Grid.toRows)
private def box27679_5_gram159_run32 : Option (Grid 12) := box27679_5_gram159_run32Rows.map Grid.ofRows
private theorem box27679_5_gram159_run32_eq : (box27679_5_gram159_run0.bind (run row27679Orientation.signs 26 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471)) = box27679_5_gram159_run32 := by decide +kernel

private theorem box27679_5_gram159_run : box27679_5_gram147_right.bind (run row27679Orientation.signs 58 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471a051a041504185baa175b573a65375a154a15031a3b8a8b7a487a187b384b781a871a47184715341a8b7a187a8b4b174a1748174b781a4715471b74197417341) = box27679_5_gram159_run32 :=
  run_from_eq row27679Orientation.signs 32 26 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471a051a041504185baa175b573a65375a154a15031a3b8a8b7a487a187b384b781a871a47184715341a8b7a187a8b4b174a1748174b781a4715471b74197417341 box27679_5_gram159_run0_eq (box27679_5_gram159_run32_eq)

def box27679_5_gram159 : Tree 12 := .close 58 0x70627651605170316140613060a9a0967385607270627581a0515041703185ba60a97385a974765375815481a871b5718571a471a051a041504185baa175b573a65375a154a15031a3b8a8b7a487a187b384b781a871a47184715341a8b7a187a8b4b174a1748174b781a4715471b74197417341
private theorem box27679_5_gram159_checked : box27679_5_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram159_run (by decide +kernel)

def box27679_5_gram147 : Tree 12 := .split 4 0xb184b19391434031 1 7 (-39408309462278) box27679_5_gram148 box27679_5_gram159
private theorem box27679_5_gram147_checked : box27679_5_gram147.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram146_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram147_run box27679_5_gram147_left_eq box27679_5_gram147_right_eq box27679_5_gram148_checked box27679_5_gram159_checked

private def box27679_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram146_right.bind (run row27679Orientation.signs 5 0x70327031b19391437341))).map Grid.toRows)
private def box27679_5_gram160_run0 : Option (Grid 12) := box27679_5_gram160_run0Rows.map Grid.ofRows
private theorem box27679_5_gram160_run0_eq : (box27679_5_gram146_right.bind (run row27679Orientation.signs 5 0x70327031b19391437341)) = box27679_5_gram160_run0 := by decide +kernel

private theorem box27679_5_gram160_run : box27679_5_gram146_right.bind (run row27679Orientation.signs 5 0x70327031b19391437341) = box27679_5_gram160_run0 :=
  box27679_5_gram160_run0_eq

private def box27679_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram160_run0 0 0 1 7 (-39408309462278) false).map Grid.toRows)
private def box27679_5_gram160_left : Option (Grid 12) := box27679_5_gram160_leftRows.map Grid.ofRows
private theorem box27679_5_gram160_left_eq : splitChild? row27679Orientation.signs box27679_5_gram160_run0 0 0 1 7 (-39408309462278) false = box27679_5_gram160_left := by decide +kernel

private def box27679_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram160_run0 0 0 1 7 (-39408309462278) true).map Grid.toRows)
private def box27679_5_gram160_right : Option (Grid 12) := box27679_5_gram160_rightRows.map Grid.ofRows
private theorem box27679_5_gram160_right_eq : splitChild? row27679Orientation.signs box27679_5_gram160_run0 0 0 1 7 (-39408309462278) true = box27679_5_gram160_right := by decide +kernel

private def box27679_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram160_left.bind (run row27679Orientation.signs 32 0xa165a673a371a187a165a673617376323210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b184817321739143437173413270))).map Grid.toRows)
private def box27679_5_gram161_run0 : Option (Grid 12) := box27679_5_gram161_run0Rows.map Grid.ofRows
private theorem box27679_5_gram161_run0_eq : (box27679_5_gram160_left.bind (run row27679Orientation.signs 32 0xa165a673a371a187a165a673617376323210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b184817321739143437173413270)) = box27679_5_gram161_run0 := by decide +kernel

private theorem box27679_5_gram161_run : box27679_5_gram160_left.bind (run row27679Orientation.signs 32 0xa165a673a371a187a165a673617376323210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b184817321739143437173413270) = box27679_5_gram161_run0 :=
  box27679_5_gram161_run0_eq

def box27679_5_gram161 : Tree 12 := .close 32 0xa165a673a371a187a165a673617376323210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b184817321739143437173413270
private theorem box27679_5_gram161_checked : box27679_5_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram161_run (by decide +kernel)

private def box27679_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram160_right.bind (run row27679Orientation.signs 5 0x80438471718381737341))).map Grid.toRows)
private def box27679_5_gram162_run0 : Option (Grid 12) := box27679_5_gram162_run0Rows.map Grid.ofRows
private theorem box27679_5_gram162_run0_eq : (box27679_5_gram160_right.bind (run row27679Orientation.signs 5 0x80438471718381737341)) = box27679_5_gram162_run0 := by decide +kernel

private theorem box27679_5_gram162_run : box27679_5_gram160_right.bind (run row27679Orientation.signs 5 0x80438471718381737341) = box27679_5_gram162_run0 :=
  box27679_5_gram162_run0_eq

def box27679_5_gram162 : Tree 12 := .close 5 0x80438471718381737341
private theorem box27679_5_gram162_checked : box27679_5_gram162.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram162_run (by decide +kernel)

def box27679_5_gram160 : Tree 12 := .split 5 0x70327031b19391437341 1 7 (-39408309462278) box27679_5_gram161 box27679_5_gram162
private theorem box27679_5_gram160_checked : box27679_5_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram146_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram160_run box27679_5_gram160_left_eq box27679_5_gram160_right_eq box27679_5_gram161_checked box27679_5_gram162_checked

def box27679_5_gram146 : Tree 12 := .split 1 0x9140 3 4 (164274934550326) box27679_5_gram147 box27679_5_gram160
theorem box27679_5_gram146_checked : box27679_5_gram146.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram146_run box27679_5_gram146_left_eq box27679_5_gram146_right_eq box27679_5_gram147_checked box27679_5_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
