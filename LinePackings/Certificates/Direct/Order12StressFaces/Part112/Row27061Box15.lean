module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27061_15_start : Option (Grid 12) := box27061_15_startRows.map Grid.ofRows
private theorem box27061_15_start_eq : (some (angleStart row27061Pattern row27061Cuts (209329421742506, 209698857649439))) = box27061_15_start := by decide +kernel

private def box27061_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_start.bind (run row27061Orientation.signs 11 0x32102160b061603161a490a4a964a653a04390439041))).map Grid.toRows)
private def box27061_15_gram0_run0 : Option (Grid 12) := box27061_15_gram0_run0Rows.map Grid.ofRows
private theorem box27061_15_gram0_run0_eq : (box27061_15_start.bind (run row27061Orientation.signs 11 0x32102160b061603161a490a4a964a653a04390439041)) = box27061_15_gram0_run0 := by decide +kernel

private theorem box27061_15_gram0_run : box27061_15_start.bind (run row27061Orientation.signs 11 0x32102160b061603161a490a4a964a653a04390439041) = box27061_15_gram0_run0 :=
  box27061_15_gram0_run0_eq

private def box27061_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram0_run0 0 0 4 11 (-106770825088421) false).map Grid.toRows)
private def box27061_15_gram0_left : Option (Grid 12) := box27061_15_gram0_leftRows.map Grid.ofRows
private theorem box27061_15_gram0_left_eq : splitChild? row27061Orientation.signs box27061_15_gram0_run0 0 0 4 11 (-106770825088421) false = box27061_15_gram0_left := by decide +kernel

private def box27061_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram0_run0 0 0 4 11 (-106770825088421) true).map Grid.toRows)
private def box27061_15_gram0_right : Option (Grid 12) := box27061_15_gram0_rightRows.map Grid.ofRows
private theorem box27061_15_gram0_right_eq : splitChild? row27061Orientation.signs box27061_15_gram0_run0 0 0 4 11 (-106770825088421) true = box27061_15_gram0_right := by decide +kernel

private def box27061_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram0_left.bind (run row27061Orientation.signs 16 0x40b990b4b094b4a0a0b4b0949043b4a093bab3a9a0b4b3a4b0a4b394b094ba64))).map Grid.toRows)
private def box27061_15_gram1_run0 : Option (Grid 12) := box27061_15_gram1_run0Rows.map Grid.ofRows
private theorem box27061_15_gram1_run0_eq : (box27061_15_gram0_left.bind (run row27061Orientation.signs 16 0x40b990b4b094b4a0a0b4b0949043b4a093bab3a9a0b4b3a4b0a4b394b094ba64)) = box27061_15_gram1_run0 := by decide +kernel

private theorem box27061_15_gram1_run : box27061_15_gram0_left.bind (run row27061Orientation.signs 16 0x40b990b4b094b4a0a0b4b0949043b4a093bab3a9a0b4b3a4b0a4b394b094ba64) = box27061_15_gram1_run0 :=
  box27061_15_gram1_run0_eq

def box27061_15_gram1 : Tree 12 := .close 16 0x40b990b4b094b4a0a0b4b0949043b4a093bab3a9a0b4b3a4b0a4b394b094ba64
private theorem box27061_15_gram1_checked : box27061_15_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_15_gram1_run (by decide +kernel)

private theorem box27061_15_gram2_run : box27061_15_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_15_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_15_gram0_right

private def box27061_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram0_right 0 0 1 11 (78990087978096) false).map Grid.toRows)
private def box27061_15_gram2_left : Option (Grid 12) := box27061_15_gram2_leftRows.map Grid.ofRows
private theorem box27061_15_gram2_left_eq : splitChild? row27061Orientation.signs box27061_15_gram0_right 0 0 1 11 (78990087978096) false = box27061_15_gram2_left := by decide +kernel

private def box27061_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram0_right 0 0 1 11 (78990087978096) true).map Grid.toRows)
private def box27061_15_gram2_right : Option (Grid 12) := box27061_15_gram2_rightRows.map Grid.ofRows
private theorem box27061_15_gram2_right_eq : splitChild? row27061Orientation.signs box27061_15_gram0_right 0 0 1 11 (78990087978096) true = box27061_15_gram2_right := by decide +kernel

private def box27061_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_15_gram3_run0 : Option (Grid 12) := box27061_15_gram3_run0Rows.map Grid.ofRows
private theorem box27061_15_gram3_run0_eq : (box27061_15_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_15_gram3_run0 := by decide +kernel

private theorem box27061_15_gram3_run : box27061_15_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_15_gram3_run0 :=
  box27061_15_gram3_run0_eq

def box27061_15_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_15_gram3_checked : box27061_15_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_15_gram3_run (by decide +kernel)

private theorem box27061_15_gram4_run : box27061_15_gram2_right.bind (run row27061Orientation.signs 0 0x0) = box27061_15_gram2_right :=
  run_from_zero row27061Orientation.signs 0 box27061_15_gram2_right

private def box27061_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram2_right 0 0 4 11 (-68323598521012) false).map Grid.toRows)
private def box27061_15_gram4_left : Option (Grid 12) := box27061_15_gram4_leftRows.map Grid.ofRows
private theorem box27061_15_gram4_left_eq : splitChild? row27061Orientation.signs box27061_15_gram2_right 0 0 4 11 (-68323598521012) false = box27061_15_gram4_left := by decide +kernel

private def box27061_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram2_right 0 0 4 11 (-68323598521012) true).map Grid.toRows)
private def box27061_15_gram4_right : Option (Grid 12) := box27061_15_gram4_rightRows.map Grid.ofRows
private theorem box27061_15_gram4_right_eq : splitChild? row27061Orientation.signs box27061_15_gram2_right 0 0 4 11 (-68323598521012) true = box27061_15_gram4_right := by decide +kernel

private def box27061_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394))).map Grid.toRows)
private def box27061_15_gram5_run0 : Option (Grid 12) := box27061_15_gram5_run0Rows.map Grid.ofRows
private theorem box27061_15_gram5_run0_eq : (box27061_15_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394)) = box27061_15_gram5_run0 := by decide +kernel

private theorem box27061_15_gram5_run : box27061_15_gram4_left.bind (run row27061Orientation.signs 2 0xb3a4b394) = box27061_15_gram5_run0 :=
  box27061_15_gram5_run0_eq

private def box27061_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram5_run0 0 0 1 11 (103546945990343) false).map Grid.toRows)
private def box27061_15_gram5_left : Option (Grid 12) := box27061_15_gram5_leftRows.map Grid.ofRows
private theorem box27061_15_gram5_left_eq : splitChild? row27061Orientation.signs box27061_15_gram5_run0 0 0 1 11 (103546945990343) false = box27061_15_gram5_left := by decide +kernel

private def box27061_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram5_run0 0 0 1 11 (103546945990343) true).map Grid.toRows)
private def box27061_15_gram5_right : Option (Grid 12) := box27061_15_gram5_rightRows.map Grid.ofRows
private theorem box27061_15_gram5_right_eq : splitChild? row27061Orientation.signs box27061_15_gram5_run0 0 0 1 11 (103546945990343) true = box27061_15_gram5_right := by decide +kernel

private theorem box27061_15_gram6_run : box27061_15_gram5_left.bind (run row27061Orientation.signs 0 0x0) = box27061_15_gram5_left :=
  run_from_zero row27061Orientation.signs 0 box27061_15_gram5_left

private def box27061_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram5_left 0 0 4 11 (-87547211804717) false).map Grid.toRows)
private def box27061_15_gram6_left : Option (Grid 12) := box27061_15_gram6_leftRows.map Grid.ofRows
private theorem box27061_15_gram6_left_eq : splitChild? row27061Orientation.signs box27061_15_gram5_left 0 0 4 11 (-87547211804717) false = box27061_15_gram6_left := by decide +kernel

private def box27061_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_15_gram5_left 0 0 4 11 (-87547211804717) true).map Grid.toRows)
private def box27061_15_gram6_right : Option (Grid 12) := box27061_15_gram6_rightRows.map Grid.ofRows
private theorem box27061_15_gram6_right_eq : splitChild? row27061Orientation.signs box27061_15_gram5_left 0 0 4 11 (-87547211804717) true = box27061_15_gram6_right := by decide +kernel

private def box27061_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram6_left.bind (run row27061Orientation.signs 32 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261a2902130321092b632b6a9648163ba5396b186915361b2612130b21032b6a0b461a46394b09465b3a1439143b261a6b496b4a3b493b490b4b3a4b0a4b394b094))).map Grid.toRows)
private def box27061_15_gram7_run0 : Option (Grid 12) := box27061_15_gram7_run0Rows.map Grid.ofRows
private theorem box27061_15_gram7_run0_eq : (box27061_15_gram6_left.bind (run row27061Orientation.signs 32 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261a2902130321092b632b6a9648163ba5396b186915361b2612130b21032b6a0b461a46394b09465b3a1439143b261a6b496b4a3b493b490b4b3a4b0a4b394b094)) = box27061_15_gram7_run0 := by decide +kernel

private def box27061_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram7_run0.bind (run row27061Orientation.signs 23 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261))).map Grid.toRows)
private def box27061_15_gram7_run32 : Option (Grid 12) := box27061_15_gram7_run32Rows.map Grid.ofRows
private theorem box27061_15_gram7_run32_eq : (box27061_15_gram7_run0.bind (run row27061Orientation.signs 23 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261)) = box27061_15_gram7_run32 := by decide +kernel

private theorem box27061_15_gram7_run : box27061_15_gram6_left.bind (run row27061Orientation.signs 55 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261a2902130321092b632b6a9648163ba5396b186915361b2612130b21032b6a0b461a46394b09465b3a1439143b261a6b496b4a3b493b490b4b3a4b0a4b394b094) = box27061_15_gram7_run32 :=
  run_from_eq row27061Orientation.signs 32 23 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261a2902130321092b632b6a9648163ba5396b186915361b2612130b21032b6a0b461a46394b09465b3a1439143b261a6b496b4a3b493b490b4b3a4b0a4b394b094 box27061_15_gram7_run0_eq (box27061_15_gram7_run32_eq)

def box27061_15_gram7 : Tree 12 := .close 55 0xba83a872b89182919261a290924042302130321091bab8a982a7a897a28792b6a9b1ba91a8918291b26192613261a2902130321092b632b6a9648163ba5396b186915361b2612130b21032b6a0b461a46394b09465b3a1439143b261a6b496b4a3b493b490b4b3a4b0a4b394b094
private theorem box27061_15_gram7_checked : box27061_15_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27061_15_gram7_run (by decide +kernel)

private def box27061_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram6_right.bind (run row27061Orientation.signs 11 0xb091b041b490b190914090b4b094b04190b4b043b341))).map Grid.toRows)
private def box27061_15_gram8_run0 : Option (Grid 12) := box27061_15_gram8_run0Rows.map Grid.ofRows
private theorem box27061_15_gram8_run0_eq : (box27061_15_gram6_right.bind (run row27061Orientation.signs 11 0xb091b041b490b190914090b4b094b04190b4b043b341)) = box27061_15_gram8_run0 := by decide +kernel

private theorem box27061_15_gram8_run : box27061_15_gram6_right.bind (run row27061Orientation.signs 11 0xb091b041b490b190914090b4b094b04190b4b043b341) = box27061_15_gram8_run0 :=
  box27061_15_gram8_run0_eq

def box27061_15_gram8 : Tree 12 := .close 11 0xb091b041b490b190914090b4b094b04190b4b043b341
private theorem box27061_15_gram8_checked : box27061_15_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27061_15_gram8_run (by decide +kernel)

def box27061_15_gram6 : Tree 12 := .split 0 0x0 4 11 (-87547211804717) box27061_15_gram7 box27061_15_gram8
private theorem box27061_15_gram6_checked : box27061_15_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27061_15_gram6_run box27061_15_gram6_left_eq box27061_15_gram6_right_eq box27061_15_gram7_checked box27061_15_gram8_checked

private def box27061_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram5_right.bind (run row27061Orientation.signs 32 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7b165a19465b1a29182919261526132619240423021303210b16565b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b261))).map Grid.toRows)
private def box27061_15_gram9_run0 : Option (Grid 12) := box27061_15_gram9_run0Rows.map Grid.ofRows
private theorem box27061_15_gram9_run0_eq : (box27061_15_gram5_right.bind (run row27061Orientation.signs 32 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7b165a19465b1a29182919261526132619240423021303210b16565b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b261)) = box27061_15_gram9_run0 := by decide +kernel

private def box27061_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram9_run0.bind (run row27061Orientation.signs 32 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b26192613261862163219240423021303210))).map Grid.toRows)
private def box27061_15_gram9_run32 : Option (Grid 12) := box27061_15_gram9_run32Rows.map Grid.ofRows
private theorem box27061_15_gram9_run32_eq : (box27061_15_gram9_run0.bind (run row27061Orientation.signs 32 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b26192613261862163219240423021303210)) = box27061_15_gram9_run32 := by decide +kernel

private def box27061_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram9_run32.bind (run row27061Orientation.signs 12 0xa287a863a6538691a2918291968192618621632153212130))).map Grid.toRows)
private def box27061_15_gram9_run64 : Option (Grid 12) := box27061_15_gram9_run64Rows.map Grid.ofRows
private theorem box27061_15_gram9_run64_eq : (box27061_15_gram9_run32.bind (run row27061Orientation.signs 12 0xa287a863a6538691a2918291968192618621632153212130)) = box27061_15_gram9_run64 := by decide +kernel

private theorem box27061_15_gram9_run : box27061_15_gram5_right.bind (run row27061Orientation.signs 76 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7b165a19465b1a29182919261526132619240423021303210b16565b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b261) = box27061_15_gram9_run64 :=
  run_from_eq row27061Orientation.signs 32 44 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7b165a19465b1a29182919261526132619240423021303210b16565b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b261 box27061_15_gram9_run0_eq (run_from_eq row27061Orientation.signs 32 12 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b26192613261862163219240423021303210 box27061_15_gram9_run32_eq (box27061_15_gram9_run64_eq))

def box27061_15_gram9 : Tree 12 := .close 76 0xa287a863a6538691a2918291968192618621632153212130321082a7a287a964a8638163a65352b18691a2918291b261926132618621632153212130321082a7816352b1a291b2619261326186216321924042302130321082a7b165a19465b1a29182919261526132619240423021303210b16565b1326121303210b16565b1326121303210b16586913261213092b632b6a1b561b5b261
private theorem box27061_15_gram9_checked : box27061_15_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_15_gram9_run (by decide +kernel)

def box27061_15_gram5 : Tree 12 := .split 2 0xb3a4b394 1 11 (103546945990343) box27061_15_gram6 box27061_15_gram9
private theorem box27061_15_gram5_checked : box27061_15_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_15_gram5_run box27061_15_gram5_left_eq box27061_15_gram5_right_eq box27061_15_gram6_checked box27061_15_gram9_checked

private def box27061_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_15_gram4_right.bind (run row27061Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27061_15_gram10_run0 : Option (Grid 12) := box27061_15_gram10_run0Rows.map Grid.ofRows
private theorem box27061_15_gram10_run0_eq : (box27061_15_gram4_right.bind (run row27061Orientation.signs 1 0x96b4)) = box27061_15_gram10_run0 := by decide +kernel

private theorem box27061_15_gram10_run : box27061_15_gram4_right.bind (run row27061Orientation.signs 1 0x96b4) = box27061_15_gram10_run0 :=
  box27061_15_gram10_run0_eq

def box27061_15_gram10 : Tree 12 := .close 1 0x96b4
private theorem box27061_15_gram10_checked : box27061_15_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_15_gram10_run (by decide +kernel)

def box27061_15_gram4 : Tree 12 := .split 0 0x0 4 11 (-68323598521012) box27061_15_gram5 box27061_15_gram10
private theorem box27061_15_gram4_checked : box27061_15_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_15_gram4_run box27061_15_gram4_left_eq box27061_15_gram4_right_eq box27061_15_gram5_checked box27061_15_gram10_checked

def box27061_15_gram2 : Tree 12 := .split 0 0x0 1 11 (78990087978096) box27061_15_gram3 box27061_15_gram4
private theorem box27061_15_gram2_checked : box27061_15_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_15_gram2_run box27061_15_gram2_left_eq box27061_15_gram2_right_eq box27061_15_gram3_checked box27061_15_gram4_checked

def box27061_15_gram0 : Tree 12 := .split 11 0x32102160b061603161a490a4a964a653a04390439041 4 11 (-106770825088421) box27061_15_gram1 box27061_15_gram2
private theorem box27061_15_gram0_checked : box27061_15_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_15_start = true :=
  Tree.checkToFrom_split_eq box27061_15_gram0_run box27061_15_gram0_left_eq box27061_15_gram0_right_eq box27061_15_gram1_checked box27061_15_gram2_checked

def box27061_15 : CoherenceTree 12 := .box box27061_15_gram0

theorem box27061_15_checked : box27061_15.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27061_15_gram0)
    box27061_15_start_eq box27061_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
