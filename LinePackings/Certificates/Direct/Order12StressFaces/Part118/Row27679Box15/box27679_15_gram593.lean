module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram579_right.bind (run row27679Orientation.signs 18 0xa471a17475a3a341a490a097a087b0848073a47153417031a397a187b083547197417341))).map Grid.toRows)
private def box27679_15_gram593_run0 : Option (Grid 12) := box27679_15_gram593_run0Rows.map Grid.ofRows
private theorem box27679_15_gram593_run0_eq : (box27679_15_gram579_right.bind (run row27679Orientation.signs 18 0xa471a17475a3a341a490a097a087b0848073a47153417031a397a187b083547197417341)) = box27679_15_gram593_run0 := by decide +kernel

private theorem box27679_15_gram593_run : box27679_15_gram579_right.bind (run row27679Orientation.signs 18 0xa471a17475a3a341a490a097a087b0848073a47153417031a397a187b083547197417341) = box27679_15_gram593_run0 :=
  box27679_15_gram593_run0_eq

private def box27679_15_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram593_run0 0 0 3 4 (149716616330681) false).map Grid.toRows)
private def box27679_15_gram593_left : Option (Grid 12) := box27679_15_gram593_leftRows.map Grid.ofRows
private theorem box27679_15_gram593_left_eq : splitChild? row27679Orientation.signs box27679_15_gram593_run0 0 0 3 4 (149716616330681) false = box27679_15_gram593_left := by decide +kernel

private def box27679_15_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram593_run0 0 0 3 4 (149716616330681) true).map Grid.toRows)
private def box27679_15_gram593_right : Option (Grid 12) := box27679_15_gram593_rightRows.map Grid.ofRows
private theorem box27679_15_gram593_right_eq : splitChild? row27679Orientation.signs box27679_15_gram593_run0 0 0 3 4 (149716616330681) true = box27679_15_gram593_right := by decide +kernel

private def box27679_15_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram593_left.bind (run row27679Orientation.signs 21 0x84a7a174817475a3a341a49084a7a0979741a4903270a087b19380739143b0439043a871734170414031))).map Grid.toRows)
private def box27679_15_gram594_run0 : Option (Grid 12) := box27679_15_gram594_run0Rows.map Grid.ofRows
private theorem box27679_15_gram594_run0_eq : (box27679_15_gram593_left.bind (run row27679Orientation.signs 21 0x84a7a174817475a3a341a49084a7a0979741a4903270a087b19380739143b0439043a871734170414031)) = box27679_15_gram594_run0 := by decide +kernel

private theorem box27679_15_gram594_run : box27679_15_gram593_left.bind (run row27679Orientation.signs 21 0x84a7a174817475a3a341a49084a7a0979741a4903270a087b19380739143b0439043a871734170414031) = box27679_15_gram594_run0 :=
  box27679_15_gram594_run0_eq

private def box27679_15_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram594_run0 0 0 1 7 (-50478680351432) false).map Grid.toRows)
private def box27679_15_gram594_left : Option (Grid 12) := box27679_15_gram594_leftRows.map Grid.ofRows
private theorem box27679_15_gram594_left_eq : splitChild? row27679Orientation.signs box27679_15_gram594_run0 0 0 1 7 (-50478680351432) false = box27679_15_gram594_left := by decide +kernel

private def box27679_15_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram594_run0 0 0 1 7 (-50478680351432) true).map Grid.toRows)
private def box27679_15_gram594_right : Option (Grid 12) := box27679_15_gram594_rightRows.map Grid.ofRows
private theorem box27679_15_gram594_right_eq : splitChild? row27679Orientation.signs box27679_15_gram594_run0 0 0 1 7 (-50478680351432) true = box27679_15_gram594_right := by decide +kernel

private def box27679_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram594_left.bind (run row27679Orientation.signs 32 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341b490a49060b984a76497a087b084a1748073765375a1b671547153417031b490a490a097a187a08761a5b084a6738073763275a184715471974173417041b490))).map Grid.toRows)
private def box27679_15_gram595_run0 : Option (Grid 12) := box27679_15_gram595_run0Rows.map Grid.ofRows
private theorem box27679_15_gram595_run0_eq : (box27679_15_gram594_left.bind (run row27679Orientation.signs 32 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341b490a49060b984a76497a087b084a1748073765375a1b671547153417031b490a490a097a187a08761a5b084a6738073763275a184715471974173417041b490)) = box27679_15_gram595_run0 := by decide +kernel

private def box27679_15_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram595_run0.bind (run row27679Orientation.signs 24 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341))).map Grid.toRows)
private def box27679_15_gram595_run32 : Option (Grid 12) := box27679_15_gram595_run32Rows.map Grid.ofRows
private theorem box27679_15_gram595_run32_eq : (box27679_15_gram595_run0.bind (run row27679Orientation.signs 24 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341)) = box27679_15_gram595_run32 := by decide +kernel

private theorem box27679_15_gram595_run : box27679_15_gram594_left.bind (run row27679Orientation.signs 56 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341b490a49060b984a76497a087b084a1748073765375a1b671547153417031b490a490a097a187a08761a5b084a6738073763275a184715471974173417041b490) = box27679_15_gram595_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341b490a49060b984a76497a087b084a1748073765375a1b671547153417031b490a490a097a187a08761a5b084a6738073763275a184715471974173417041b490 box27679_15_gram595_run0_eq (box27679_15_gram595_run32_eq)

def box27679_15_gram595 : Tree 12 := .close 56 0x1063607276b1b781b140b09661a5b0846072a690b49060b984a7b096b0848174b064a6537653607275a1a971a3415341b490a49060b984a76497a087b084a1748073765375a1b671547153417031b490a490a097a187a08761a5b084a6738073763275a184715471974173417041b490
private theorem box27679_15_gram595_checked : box27679_15_gram595.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram594_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram595_run (by decide +kernel)

private def box27679_15_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram594_right.bind (run row27679Orientation.signs 15 0x706260a9a653765375a1a091a971a34153417031a187a174547197417341))).map Grid.toRows)
private def box27679_15_gram596_run0 : Option (Grid 12) := box27679_15_gram596_run0Rows.map Grid.ofRows
private theorem box27679_15_gram596_run0_eq : (box27679_15_gram594_right.bind (run row27679Orientation.signs 15 0x706260a9a653765375a1a091a971a34153417031a187a174547197417341)) = box27679_15_gram596_run0 := by decide +kernel

private theorem box27679_15_gram596_run : box27679_15_gram594_right.bind (run row27679Orientation.signs 15 0x706260a9a653765375a1a091a971a34153417031a187a174547197417341) = box27679_15_gram596_run0 :=
  box27679_15_gram596_run0_eq

def box27679_15_gram596 : Tree 12 := .close 15 0x706260a9a653765375a1a091a971a34153417031a187a174547197417341
private theorem box27679_15_gram596_checked : box27679_15_gram596.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram594_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram596_run (by decide +kernel)

def box27679_15_gram594 : Tree 12 := .split 21 0x84a7a174817475a3a341a49084a7a0979741a4903270a087b19380739143b0439043a871734170414031 1 7 (-50478680351432) box27679_15_gram595 box27679_15_gram596
private theorem box27679_15_gram594_checked : box27679_15_gram594.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram593_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram594_run box27679_15_gram594_left_eq box27679_15_gram594_right_eq box27679_15_gram595_checked box27679_15_gram596_checked

private def box27679_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram593_right.bind (run row27679Orientation.signs 32 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b06476536072a490b64084a7a09775a3a65376536072a971a8719741a34197317031b490a490a087b08475a3a0738073765364539143b0439043a3417341534170414031))).map Grid.toRows)
private def box27679_15_gram597_run0 : Option (Grid 12) := box27679_15_gram597_run0Rows.map Grid.ofRows
private theorem box27679_15_gram597_run0_eq : (box27679_15_gram593_right.bind (run row27679Orientation.signs 32 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b06476536072a490b64084a7a09775a3a65376536072a971a8719741a34197317031b490a490a087b08475a3a0738073765364539143b0439043a3417341534170414031)) = box27679_15_gram597_run0 := by decide +kernel

private def box27679_15_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram597_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b0647653))).map Grid.toRows)
private def box27679_15_gram597_run32 : Option (Grid 12) := box27679_15_gram597_run32Rows.map Grid.ofRows
private theorem box27679_15_gram597_run32_eq : (box27679_15_gram597_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b0647653)) = box27679_15_gram597_run32 := by decide +kernel

private def box27679_15_gram597_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram597_run32.bind (run row27679Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27679_15_gram597_run64 : Option (Grid 12) := box27679_15_gram597_run64Rows.map Grid.ofRows
private theorem box27679_15_gram597_run64_eq : (box27679_15_gram597_run32.bind (run row27679Orientation.signs 1 0x1063)) = box27679_15_gram597_run64 := by decide +kernel

private theorem box27679_15_gram597_run : box27679_15_gram593_right.bind (run row27679Orientation.signs 65 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b06476536072a490b64084a7a09775a3a65376536072a971a8719741a34197317031b490a490a087b08475a3a0738073765364539143b0439043a3417341534170414031) = box27679_15_gram597_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b06476536072a490b64084a7a09775a3a65376536072a971a8719741a34197317031b490a490a087b08475a3a0738073765364539143b0439043a3417341534170414031 box27679_15_gram597_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b0647653 box27679_15_gram597_run32_eq (box27679_15_gram597_run64_eq))

def box27679_15_gram597 : Tree 12 := .close 65 0x10636072768161a586b46431b690a690b490649060b984a7a08761a5b084a1748174b06460727062a971a690b490a490649060b984a7a087a096b084a174b06476536072a490b64084a7a09775a3a65376536072a971a8719741a34197317031b490a490a087b08475a3a0738073765364539143b0439043a3417341534170414031
private theorem box27679_15_gram597_checked : box27679_15_gram597.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram593_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram597_run (by decide +kernel)

def box27679_15_gram593 : Tree 12 := .split 18 0xa471a17475a3a341a490a097a087b0848073a47153417031a397a187b083547197417341 3 4 (149716616330681) box27679_15_gram594 box27679_15_gram597
theorem box27679_15_gram593_checked : box27679_15_gram593.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram579_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram593_run box27679_15_gram593_left_eq box27679_15_gram593_right_eq box27679_15_gram594_checked box27679_15_gram597_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
