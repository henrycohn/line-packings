module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram371_right.bind (run row19941Orientation.signs 16 0x6052603250212130321021b5b2532130321021b5b25321303210a2b521b5b253))).map Grid.toRows)
private def box19941_28_gram381_run0 : Option (Grid 12) := box19941_28_gram381_run0Rows.map Grid.ofRows
private theorem box19941_28_gram381_run0_eq : (box19941_28_gram371_right.bind (run row19941Orientation.signs 16 0x6052603250212130321021b5b2532130321021b5b25321303210a2b521b5b253)) = box19941_28_gram381_run0 := by decide +kernel

private theorem box19941_28_gram381_run : box19941_28_gram371_right.bind (run row19941Orientation.signs 16 0x6052603250212130321021b5b2532130321021b5b25321303210a2b521b5b253) = box19941_28_gram381_run0 :=
  box19941_28_gram381_run0_eq

private def box19941_28_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram381_run0 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram381_left : Option (Grid 12) := box19941_28_gram381_leftRows.map Grid.ofRows
private theorem box19941_28_gram381_left_eq : splitChild? row19941Orientation.signs box19941_28_gram381_run0 0 0 4 11 (96415740332583) false = box19941_28_gram381_left := by decide +kernel

private def box19941_28_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram381_run0 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram381_right : Option (Grid 12) := box19941_28_gram381_rightRows.map Grid.ofRows
private theorem box19941_28_gram381_right_eq : splitChild? row19941Orientation.signs box19941_28_gram381_run0 0 0 4 11 (96415740332583) true = box19941_28_gram381_right := by decide +kernel

private theorem box19941_28_gram382_run : box19941_28_gram381_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram381_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram381_left

private def box19941_28_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram381_left 0 0 1 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram382_left : Option (Grid 12) := box19941_28_gram382_leftRows.map Grid.ofRows
private theorem box19941_28_gram382_left_eq : splitChild? row19941Orientation.signs box19941_28_gram381_left 0 0 1 11 (107688636678228) false = box19941_28_gram382_left := by decide +kernel

private def box19941_28_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram381_left 0 0 1 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram382_right : Option (Grid 12) := box19941_28_gram382_rightRows.map Grid.ofRows
private theorem box19941_28_gram382_right_eq : splitChild? row19941Orientation.signs box19941_28_gram381_left 0 0 1 11 (107688636678228) true = box19941_28_gram382_right := by decide +kernel

private def box19941_28_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram382_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536265327531321021b5a354b253536260526532a5b14351502121306320321021b5a1b454b1))).map Grid.toRows)
private def box19941_28_gram383_run0 : Option (Grid 12) := box19941_28_gram383_run0Rows.map Grid.ofRows
private theorem box19941_28_gram383_run0_eq : (box19941_28_gram382_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536265327531321021b5a354b253536260526532a5b14351502121306320321021b5a1b454b1)) = box19941_28_gram383_run0 := by decide +kernel

private theorem box19941_28_gram383_run : box19941_28_gram382_left.bind (run row19941Orientation.signs 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536265327531321021b5a354b253536260526532a5b14351502121306320321021b5a1b454b1) = box19941_28_gram383_run0 :=
  box19941_28_gram383_run0_eq

def box19941_28_gram383 : Tree 12 := .close 30 0xa36263203210a276a3b521b5a2b372b3a653b2537253536265327531321021b5a354b253536260526532a5b14351502121306320321021b5a1b454b1
private theorem box19941_28_gram383_checked : box19941_28_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram382_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram383_run (by decide +kernel)

private def box19941_28_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram382_right.bind (run row19941Orientation.signs 17 0x70b4657174bab754a341403174ba75b4b754435175ba74baa5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_28_gram384_run0 : Option (Grid 12) := box19941_28_gram384_run0Rows.map Grid.ofRows
private theorem box19941_28_gram384_run0_eq : (box19941_28_gram382_right.bind (run row19941Orientation.signs 17 0x70b4657174bab754a341403174ba75b4b754435175ba74baa5b4a1b454b1b051b731)) = box19941_28_gram384_run0 := by decide +kernel

private theorem box19941_28_gram384_run : box19941_28_gram382_right.bind (run row19941Orientation.signs 17 0x70b4657174bab754a341403174ba75b4b754435175ba74baa5b4a1b454b1b051b731) = box19941_28_gram384_run0 :=
  box19941_28_gram384_run0_eq

private def box19941_28_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram384_run0 0 0 3 11 (-85142843986939) false).map Grid.toRows)
private def box19941_28_gram384_left : Option (Grid 12) := box19941_28_gram384_leftRows.map Grid.ofRows
private theorem box19941_28_gram384_left_eq : splitChild? row19941Orientation.signs box19941_28_gram384_run0 0 0 3 11 (-85142843986939) false = box19941_28_gram384_left := by decide +kernel

private def box19941_28_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram384_run0 0 0 3 11 (-85142843986939) true).map Grid.toRows)
private def box19941_28_gram384_right : Option (Grid 12) := box19941_28_gram384_rightRows.map Grid.ofRows
private theorem box19941_28_gram384_right_eq : splitChild? row19941Orientation.signs box19941_28_gram384_run0 0 0 3 11 (-85142843986939) true = box19941_28_gram384_right := by decide +kernel

private def box19941_28_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram384_left.bind (run row19941Orientation.signs 10 0x65326320321021b5605250b181b3b073b253b731))).map Grid.toRows)
private def box19941_28_gram385_run0 : Option (Grid 12) := box19941_28_gram385_run0Rows.map Grid.ofRows
private theorem box19941_28_gram385_run0_eq : (box19941_28_gram384_left.bind (run row19941Orientation.signs 10 0x65326320321021b5605250b181b3b073b253b731)) = box19941_28_gram385_run0 := by decide +kernel

private theorem box19941_28_gram385_run : box19941_28_gram384_left.bind (run row19941Orientation.signs 10 0x65326320321021b5605250b181b3b073b253b731) = box19941_28_gram385_run0 :=
  box19941_28_gram385_run0_eq

private def box19941_28_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram385_run0 0 0 4 11 (85142843986937) false).map Grid.toRows)
private def box19941_28_gram385_left : Option (Grid 12) := box19941_28_gram385_leftRows.map Grid.ofRows
private theorem box19941_28_gram385_left_eq : splitChild? row19941Orientation.signs box19941_28_gram385_run0 0 0 4 11 (85142843986937) false = box19941_28_gram385_left := by decide +kernel

private def box19941_28_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram385_run0 0 0 4 11 (85142843986937) true).map Grid.toRows)
private def box19941_28_gram385_right : Option (Grid 12) := box19941_28_gram385_rightRows.map Grid.ofRows
private theorem box19941_28_gram385_right_eq : splitChild? row19941Orientation.signs box19941_28_gram385_run0 0 0 4 11 (85142843986937) true = box19941_28_gram385_right := by decide +kernel

private def box19941_28_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram385_left.bind (run row19941Orientation.signs 29 0xb265b6a365a3b2a3a263b653a653653263b060b3b632b6a7a6326320321021b5a653b253a2536052a341504140314351534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_28_gram386_run0 : Option (Grid 12) := box19941_28_gram386_run0Rows.map Grid.ofRows
private theorem box19941_28_gram386_run0_eq : (box19941_28_gram385_left.bind (run row19941Orientation.signs 29 0xb265b6a365a3b2a3a263b653a653653263b060b3b632b6a7a6326320321021b5a653b253a2536052a341504140314351534143baa5b4a1b454b1)) = box19941_28_gram386_run0 := by decide +kernel

private theorem box19941_28_gram386_run : box19941_28_gram385_left.bind (run row19941Orientation.signs 29 0xb265b6a365a3b2a3a263b653a653653263b060b3b632b6a7a6326320321021b5a653b253a2536052a341504140314351534143baa5b4a1b454b1) = box19941_28_gram386_run0 :=
  box19941_28_gram386_run0_eq

def box19941_28_gram386 : Tree 12 := .close 29 0xb265b6a365a3b2a3a263b653a653653263b060b3b632b6a7a6326320321021b5a653b253a2536052a341504140314351534143baa5b4a1b454b1
private theorem box19941_28_gram386_checked : box19941_28_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram385_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram386_run (by decide +kernel)

private def box19941_28_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram385_right.bind (run row19941Orientation.signs 32 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b197819081b671b741904174ba917487b38073a6536152653260329781b741632074ba91a4b974a97487b36052b741a34153415041403174ba43ba71baa9b4a5b4a1b4))).map Grid.toRows)
private def box19941_28_gram387_run0 : Option (Grid 12) := box19941_28_gram387_run0Rows.map Grid.ofRows
private theorem box19941_28_gram387_run0_eq : (box19941_28_gram385_right.bind (run row19941Orientation.signs 32 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b197819081b671b741904174ba917487b38073a6536152653260329781b741632074ba91a4b974a97487b36052b741a34153415041403174ba43ba71baa9b4a5b4a1b4)) = box19941_28_gram387_run0 := by decide +kernel

private def box19941_28_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram387_run0.bind (run row19941Orientation.signs 32 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b19781))).map Grid.toRows)
private def box19941_28_gram387_run32 : Option (Grid 12) := box19941_28_gram387_run32Rows.map Grid.ofRows
private theorem box19941_28_gram387_run32_eq : (box19941_28_gram387_run0.bind (run row19941Orientation.signs 32 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b19781)) = box19941_28_gram387_run32 := by decide +kernel

private def box19941_28_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram387_run32.bind (run row19941Orientation.signs 28 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a632))).map Grid.toRows)
private def box19941_28_gram387_run64 : Option (Grid 12) := box19941_28_gram387_run64Rows.map Grid.ofRows
private theorem box19941_28_gram387_run64_eq : (box19941_28_gram387_run32.bind (run row19941Orientation.signs 28 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a632)) = box19941_28_gram387_run64 := by decide +kernel

private theorem box19941_28_gram387_run : box19941_28_gram385_right.bind (run row19941Orientation.signs 92 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b197819081b671b741904174ba917487b38073a6536152653260329781b741632074ba91a4b974a97487b36052b741a34153415041403174ba43ba71baa9b4a5b4a1b4) = box19941_28_gram387_run64 :=
  run_from_eq row19941Orientation.signs 32 60 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b197819081b671b741904174ba917487b38073a6536152653260329781b741632074ba91a4b974a97487b36052b741a34153415041403174ba43ba71baa9b4a5b4a1b4 box19941_28_gram387_run0_eq (run_from_eq row19941Orientation.signs 32 28 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b19781 box19941_28_gram387_run32_eq (box19941_28_gram387_run64_eq))

def box19941_28_gram387 : Tree 12 := .close 92 0xb1a6a19661a5a675a16575b461b4a9749174b6a3a563b653a65361526532976163b06490612074ba63b8b6a761b4609490749062b632a63264b197816381b671b7416120321074baa29621b561b46094907487b3b253a25390629781b671b74164b092b0213074bab6a7b9749174907487b3906292b197819081b671b741904174ba917487b38073a6536152653260329781b741632074ba91a4b974a97487b36052b741a34153415041403174ba43ba71baa9b4a5b4a1b4
private theorem box19941_28_gram387_checked : box19941_28_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram387_run (by decide +kernel)

def box19941_28_gram385 : Tree 12 := .split 10 0x65326320321021b5605250b181b3b073b253b731 4 11 (85142843986937) box19941_28_gram386 box19941_28_gram387
private theorem box19941_28_gram385_checked : box19941_28_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram384_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram385_run box19941_28_gram385_left_eq box19941_28_gram385_right_eq box19941_28_gram386_checked box19941_28_gram387_checked

private def box19941_28_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram384_right.bind (run row19941Orientation.signs 32 0xb06363b263a2a3626052b632b251b05150315021213063203210b6a7a27621b5a2b372b3a653b253725353626052653250414031b73021306320321043ba21b5a5b3b073b253))).map Grid.toRows)
private def box19941_28_gram388_run0 : Option (Grid 12) := box19941_28_gram388_run0Rows.map Grid.ofRows
private theorem box19941_28_gram388_run0_eq : (box19941_28_gram384_right.bind (run row19941Orientation.signs 32 0xb06363b263a2a3626052b632b251b05150315021213063203210b6a7a27621b5a2b372b3a653b253725353626052653250414031b73021306320321043ba21b5a5b3b073b253)) = box19941_28_gram388_run0 := by decide +kernel

private def box19941_28_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram388_run0.bind (run row19941Orientation.signs 3 0xb06363b263a2))).map Grid.toRows)
private def box19941_28_gram388_run32 : Option (Grid 12) := box19941_28_gram388_run32Rows.map Grid.ofRows
private theorem box19941_28_gram388_run32_eq : (box19941_28_gram388_run0.bind (run row19941Orientation.signs 3 0xb06363b263a2)) = box19941_28_gram388_run32 := by decide +kernel

private theorem box19941_28_gram388_run : box19941_28_gram384_right.bind (run row19941Orientation.signs 35 0xb06363b263a2a3626052b632b251b05150315021213063203210b6a7a27621b5a2b372b3a653b253725353626052653250414031b73021306320321043ba21b5a5b3b073b253) = box19941_28_gram388_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb06363b263a2a3626052b632b251b05150315021213063203210b6a7a27621b5a2b372b3a653b253725353626052653250414031b73021306320321043ba21b5a5b3b073b253 box19941_28_gram388_run0_eq (box19941_28_gram388_run32_eq)

def box19941_28_gram388 : Tree 12 := .close 35 0xb06363b263a2a3626052b632b251b05150315021213063203210b6a7a27621b5a2b372b3a653b253725353626052653250414031b73021306320321043ba21b5a5b3b073b253
private theorem box19941_28_gram388_checked : box19941_28_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram384_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram388_run (by decide +kernel)

def box19941_28_gram384 : Tree 12 := .split 17 0x70b4657174bab754a341403174ba75b4b754435175ba74baa5b4a1b454b1b051b731 3 11 (-85142843986939) box19941_28_gram385 box19941_28_gram388
private theorem box19941_28_gram384_checked : box19941_28_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram382_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram384_run box19941_28_gram384_left_eq box19941_28_gram384_right_eq box19941_28_gram385_checked box19941_28_gram388_checked

def box19941_28_gram382 : Tree 12 := .split 0 0x0 1 11 (107688636678228) box19941_28_gram383 box19941_28_gram384
private theorem box19941_28_gram382_checked : box19941_28_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram381_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram382_run box19941_28_gram382_left_eq box19941_28_gram382_right_eq box19941_28_gram383_checked box19941_28_gram384_checked

private def box19941_28_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram381_right.bind (run row19941Orientation.signs 2 0xa1b46120))).map Grid.toRows)
private def box19941_28_gram389_run0 : Option (Grid 12) := box19941_28_gram389_run0Rows.map Grid.ofRows
private theorem box19941_28_gram389_run0_eq : (box19941_28_gram381_right.bind (run row19941Orientation.signs 2 0xa1b46120)) = box19941_28_gram389_run0 := by decide +kernel

private theorem box19941_28_gram389_run : box19941_28_gram381_right.bind (run row19941Orientation.signs 2 0xa1b46120) = box19941_28_gram389_run0 :=
  box19941_28_gram389_run0_eq

private def box19941_28_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram389_run0 0 0 1 11 (107688636678228) false).map Grid.toRows)
private def box19941_28_gram389_left : Option (Grid 12) := box19941_28_gram389_leftRows.map Grid.ofRows
private theorem box19941_28_gram389_left_eq : splitChild? row19941Orientation.signs box19941_28_gram389_run0 0 0 1 11 (107688636678228) false = box19941_28_gram389_left := by decide +kernel

private def box19941_28_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram389_run0 0 0 1 11 (107688636678228) true).map Grid.toRows)
private def box19941_28_gram389_right : Option (Grid 12) := box19941_28_gram389_rightRows.map Grid.ofRows
private theorem box19941_28_gram389_right_eq : splitChild? row19941Orientation.signs box19941_28_gram389_run0 0 0 1 11 (107688636678228) true = box19941_28_gram389_right := by decide +kernel

private def box19941_28_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram389_left.bind (run row19941Orientation.signs 32 0xa362a632a2b1213063203210a27621b5a37575b4a5b372b3a653b253725353627531321074ba21b5b754a354b2535362605265324351502121306320321075ba74ba21b5a5b154b1b731))).map Grid.toRows)
private def box19941_28_gram390_run0 : Option (Grid 12) := box19941_28_gram390_run0Rows.map Grid.ofRows
private theorem box19941_28_gram390_run0_eq : (box19941_28_gram389_left.bind (run row19941Orientation.signs 32 0xa362a632a2b1213063203210a27621b5a37575b4a5b372b3a653b253725353627531321074ba21b5b754a354b2535362605265324351502121306320321075ba74ba21b5a5b154b1b731)) = box19941_28_gram390_run0 := by decide +kernel

private def box19941_28_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram390_run0.bind (run row19941Orientation.signs 5 0xa362a632a2b121306320))).map Grid.toRows)
private def box19941_28_gram390_run32 : Option (Grid 12) := box19941_28_gram390_run32Rows.map Grid.ofRows
private theorem box19941_28_gram390_run32_eq : (box19941_28_gram390_run0.bind (run row19941Orientation.signs 5 0xa362a632a2b121306320)) = box19941_28_gram390_run32 := by decide +kernel

private theorem box19941_28_gram390_run : box19941_28_gram389_left.bind (run row19941Orientation.signs 37 0xa362a632a2b1213063203210a27621b5a37575b4a5b372b3a653b253725353627531321074ba21b5b754a354b2535362605265324351502121306320321075ba74ba21b5a5b154b1b731) = box19941_28_gram390_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xa362a632a2b1213063203210a27621b5a37575b4a5b372b3a653b253725353627531321074ba21b5b754a354b2535362605265324351502121306320321075ba74ba21b5a5b154b1b731 box19941_28_gram390_run0_eq (box19941_28_gram390_run32_eq)

def box19941_28_gram390 : Tree 12 := .close 37 0xa362a632a2b1213063203210a27621b5a37575b4a5b372b3a653b253725353627531321074ba21b5b754a354b2535362605265324351502121306320321075ba74ba21b5a5b154b1b731
private theorem box19941_28_gram390_checked : box19941_28_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram389_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram390_run (by decide +kernel)

private def box19941_28_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram389_right.bind (run row19941Orientation.signs 32 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3a65361526532b671b74174ba63b891a4a974b073b6716571b741703174ba71ba75b470b4a354b073a5b170814351b74174baa1b475a481b3a5b154b1b051b731))).map Grid.toRows)
private def box19941_28_gram391_run0 : Option (Grid 12) := box19941_28_gram391_run0Rows.map Grid.ofRows
private theorem box19941_28_gram391_run0_eq : (box19941_28_gram389_right.bind (run row19941Orientation.signs 32 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3a65361526532b671b74174ba63b891a4a974b073b6716571b741703174ba71ba75b470b4a354b073a5b170814351b74174baa1b475a481b3a5b154b1b051b731)) = box19941_28_gram391_run0 := by decide +kernel

private def box19941_28_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram391_run0.bind (run row19941Orientation.signs 32 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3))).map Grid.toRows)
private def box19941_28_gram391_run32 : Option (Grid 12) := box19941_28_gram391_run32Rows.map Grid.ofRows
private theorem box19941_28_gram391_run32_eq : (box19941_28_gram391_run0.bind (run row19941Orientation.signs 32 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3)) = box19941_28_gram391_run32 := by decide +kernel

private def box19941_28_gram391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram391_run32.bind (run row19941Orientation.signs 18 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b3))).map Grid.toRows)
private def box19941_28_gram391_run64 : Option (Grid 12) := box19941_28_gram391_run64Rows.map Grid.ofRows
private theorem box19941_28_gram391_run64_eq : (box19941_28_gram391_run32.bind (run row19941Orientation.signs 18 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b3)) = box19941_28_gram391_run64 := by decide +kernel

private theorem box19941_28_gram391_run : box19941_28_gram389_right.bind (run row19941Orientation.signs 82 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3a65361526532b671b74174ba63b891a4a974b073b6716571b741703174ba71ba75b470b4a354b073a5b170814351b74174baa1b475a481b3a5b154b1b051b731) = box19941_28_gram391_run64 :=
  run_from_eq row19941Orientation.signs 32 50 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3a65361526532b671b74174ba63b891a4a974b073b6716571b741703174ba71ba75b470b4a354b073a5b170814351b74174baa1b475a481b3a5b154b1b051b731 box19941_28_gram391_run0_eq (run_from_eq row19941Orientation.signs 32 18 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3 box19941_28_gram391_run32_eq (box19941_28_gram391_run64_eq))

def box19941_28_gram391 : Tree 12 := .close 82 0xa3b5a365a6b3a5b365b3a563b653a6535362653263b03210a3b7b6a7219661b4917460b397836152b632653264b192b19371b74174ba93b863b8b6a764a761b4b974a674917487b397836152b632653264b1b671b74174ba93b863b8b6a76175b97487b3a65361526532b671b74174ba63b891a4a974b073b6716571b741703174ba71ba75b470b4a354b073a5b170814351b74174baa1b475a481b3a5b154b1b051b731
private theorem box19941_28_gram391_checked : box19941_28_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram389_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram391_run (by decide +kernel)

def box19941_28_gram389 : Tree 12 := .split 2 0xa1b46120 1 11 (107688636678228) box19941_28_gram390 box19941_28_gram391
private theorem box19941_28_gram389_checked : box19941_28_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram381_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram389_run box19941_28_gram389_left_eq box19941_28_gram389_right_eq box19941_28_gram390_checked box19941_28_gram391_checked

def box19941_28_gram381 : Tree 12 := .split 16 0x6052603250212130321021b5b2532130321021b5b25321303210a2b521b5b253 4 11 (96415740332583) box19941_28_gram382 box19941_28_gram389
theorem box19941_28_gram381_checked : box19941_28_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram371_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram381_run box19941_28_gram381_left_eq box19941_28_gram381_right_eq box19941_28_gram382_checked box19941_28_gram389_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
