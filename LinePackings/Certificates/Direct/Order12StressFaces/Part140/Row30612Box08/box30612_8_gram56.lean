module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30612_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram26_right.bind (run row30612Orientation.signs 1 0x85a7))).map Grid.toRows)
private def box30612_8_gram56_run0 : Option (Grid 12) := box30612_8_gram56_run0Rows.map Grid.ofRows
private theorem box30612_8_gram56_run0_eq : (box30612_8_gram26_right.bind (run row30612Orientation.signs 1 0x85a7)) = box30612_8_gram56_run0 := by decide +kernel

private theorem box30612_8_gram56_run : box30612_8_gram26_right.bind (run row30612Orientation.signs 1 0x85a7) = box30612_8_gram56_run0 :=
  box30612_8_gram56_run0_eq

private def box30612_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram56_run0 0 0 8 9 (92944708016892) false).map Grid.toRows)
private def box30612_8_gram56_left : Option (Grid 12) := box30612_8_gram56_leftRows.map Grid.ofRows
private theorem box30612_8_gram56_left_eq : splitChild? row30612Orientation.signs box30612_8_gram56_run0 0 0 8 9 (92944708016892) false = box30612_8_gram56_left := by decide +kernel

private def box30612_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram56_run0 0 0 8 9 (92944708016892) true).map Grid.toRows)
private def box30612_8_gram56_right : Option (Grid 12) := box30612_8_gram56_rightRows.map Grid.ofRows
private theorem box30612_8_gram56_right_eq : splitChild? row30612Orientation.signs box30612_8_gram56_run0 0 0 8 9 (92944708016892) true = box30612_8_gram56_right := by decide +kernel

private def box30612_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram56_left.bind (run row30612Orientation.signs 1 0x8693))).map Grid.toRows)
private def box30612_8_gram57_run0 : Option (Grid 12) := box30612_8_gram57_run0Rows.map Grid.ofRows
private theorem box30612_8_gram57_run0_eq : (box30612_8_gram56_left.bind (run row30612Orientation.signs 1 0x8693)) = box30612_8_gram57_run0 := by decide +kernel

private theorem box30612_8_gram57_run : box30612_8_gram56_left.bind (run row30612Orientation.signs 1 0x8693) = box30612_8_gram57_run0 :=
  box30612_8_gram57_run0_eq

private def box30612_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram57_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box30612_8_gram57_left : Option (Grid 12) := box30612_8_gram57_leftRows.map Grid.ofRows
private theorem box30612_8_gram57_left_eq : splitChild? row30612Orientation.signs box30612_8_gram57_run0 0 0 8 10 (-83293727974209) false = box30612_8_gram57_left := by decide +kernel

private def box30612_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram57_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box30612_8_gram57_right : Option (Grid 12) := box30612_8_gram57_rightRows.map Grid.ofRows
private theorem box30612_8_gram57_right_eq : splitChild? row30612Orientation.signs box30612_8_gram57_run0 0 0 8 10 (-83293727974209) true = box30612_8_gram57_right := by decide +kernel

private def box30612_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram57_left.bind (run row30612Orientation.signs 12 0xa2b8b2a8a29892a682baa298a2b7a2978297b7a897a882a7))).map Grid.toRows)
private def box30612_8_gram58_run0 : Option (Grid 12) := box30612_8_gram58_run0Rows.map Grid.ofRows
private theorem box30612_8_gram58_run0_eq : (box30612_8_gram57_left.bind (run row30612Orientation.signs 12 0xa2b8b2a8a29892a682baa298a2b7a2978297b7a897a882a7)) = box30612_8_gram58_run0 := by decide +kernel

private theorem box30612_8_gram58_run : box30612_8_gram57_left.bind (run row30612Orientation.signs 12 0xa2b8b2a8a29892a682baa298a2b7a2978297b7a897a882a7) = box30612_8_gram58_run0 :=
  box30612_8_gram58_run0_eq

def box30612_8_gram58 : Tree 12 := .close 12 0xa2b8b2a8a29892a682baa298a2b7a2978297b7a897a882a7
private theorem box30612_8_gram58_checked : box30612_8_gram58.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram58_run (by decide +kernel)

private def box30612_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram57_right.bind (run row30612Orientation.signs 2 0x86a986a4))).map Grid.toRows)
private def box30612_8_gram59_run0 : Option (Grid 12) := box30612_8_gram59_run0Rows.map Grid.ofRows
private theorem box30612_8_gram59_run0_eq : (box30612_8_gram57_right.bind (run row30612Orientation.signs 2 0x86a986a4)) = box30612_8_gram59_run0 := by decide +kernel

private theorem box30612_8_gram59_run : box30612_8_gram57_right.bind (run row30612Orientation.signs 2 0x86a986a4) = box30612_8_gram59_run0 :=
  box30612_8_gram59_run0_eq

def box30612_8_gram59 : Tree 12 := .close 2 0x86a986a4
private theorem box30612_8_gram59_checked : box30612_8_gram59.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram59_run (by decide +kernel)

def box30612_8_gram57 : Tree 12 := .split 1 0x8693 8 10 (-83293727974209) box30612_8_gram58 box30612_8_gram59
private theorem box30612_8_gram57_checked : box30612_8_gram57.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram57_run box30612_8_gram57_left_eq box30612_8_gram57_right_eq box30612_8_gram58_checked box30612_8_gram59_checked

private def box30612_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram56_right.bind (run row30612Orientation.signs 2 0x86b9b398))).map Grid.toRows)
private def box30612_8_gram60_run0 : Option (Grid 12) := box30612_8_gram60_run0Rows.map Grid.ofRows
private theorem box30612_8_gram60_run0_eq : (box30612_8_gram56_right.bind (run row30612Orientation.signs 2 0x86b9b398)) = box30612_8_gram60_run0 := by decide +kernel

private theorem box30612_8_gram60_run : box30612_8_gram56_right.bind (run row30612Orientation.signs 2 0x86b9b398) = box30612_8_gram60_run0 :=
  box30612_8_gram60_run0_eq

private def box30612_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram60_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box30612_8_gram60_left : Option (Grid 12) := box30612_8_gram60_leftRows.map Grid.ofRows
private theorem box30612_8_gram60_left_eq : splitChild? row30612Orientation.signs box30612_8_gram60_run0 0 0 8 10 (-83293727974209) false = box30612_8_gram60_left := by decide +kernel

private def box30612_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram60_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box30612_8_gram60_right : Option (Grid 12) := box30612_8_gram60_rightRows.map Grid.ofRows
private theorem box30612_8_gram60_right_eq : splitChild? row30612Orientation.signs box30612_8_gram60_run0 0 0 8 10 (-83293727974209) true = box30612_8_gram60_right := by decide +kernel

private def box30612_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram60_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a885a782a7))).map Grid.toRows)
private def box30612_8_gram61_run0 : Option (Grid 12) := box30612_8_gram61_run0Rows.map Grid.ofRows
private theorem box30612_8_gram61_run0_eq : (box30612_8_gram60_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a885a782a7)) = box30612_8_gram61_run0 := by decide +kernel

private theorem box30612_8_gram61_run : box30612_8_gram60_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a885a782a7) = box30612_8_gram61_run0 :=
  box30612_8_gram61_run0_eq

private def box30612_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram61_run0 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box30612_8_gram61_left : Option (Grid 12) := box30612_8_gram61_leftRows.map Grid.ofRows
private theorem box30612_8_gram61_left_eq : splitChild? row30612Orientation.signs box30612_8_gram61_run0 0 0 8 9 (103456097360774) false = box30612_8_gram61_left := by decide +kernel

private def box30612_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram61_run0 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box30612_8_gram61_right : Option (Grid 12) := box30612_8_gram61_rightRows.map Grid.ofRows
private theorem box30612_8_gram61_right_eq : splitChild? row30612Orientation.signs box30612_8_gram61_run0 0 0 8 9 (103456097360774) true = box30612_8_gram61_right := by decide +kernel

private def box30612_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram61_left.bind (run row30612Orientation.signs 25 0xa2877684316086b963b9b68363b982b986a792a67684b68386b963b9739886a7a287b695768486b973b982b995b8b3988297))).map Grid.toRows)
private def box30612_8_gram62_run0 : Option (Grid 12) := box30612_8_gram62_run0Rows.map Grid.ofRows
private theorem box30612_8_gram62_run0_eq : (box30612_8_gram61_left.bind (run row30612Orientation.signs 25 0xa2877684316086b963b9b68363b982b986a792a67684b68386b963b9739886a7a287b695768486b973b982b995b8b3988297)) = box30612_8_gram62_run0 := by decide +kernel

private theorem box30612_8_gram62_run : box30612_8_gram61_left.bind (run row30612Orientation.signs 25 0xa2877684316086b963b9b68363b982b986a792a67684b68386b963b9739886a7a287b695768486b973b982b995b8b3988297) = box30612_8_gram62_run0 :=
  box30612_8_gram62_run0_eq

private def box30612_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram62_run0 0 0 8 10 (-88635463576270) false).map Grid.toRows)
private def box30612_8_gram62_left : Option (Grid 12) := box30612_8_gram62_leftRows.map Grid.ofRows
private theorem box30612_8_gram62_left_eq : splitChild? row30612Orientation.signs box30612_8_gram62_run0 0 0 8 10 (-88635463576270) false = box30612_8_gram62_left := by decide +kernel

private def box30612_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram62_run0 0 0 8 10 (-88635463576270) true).map Grid.toRows)
private def box30612_8_gram62_right : Option (Grid 12) := box30612_8_gram62_rightRows.map Grid.ofRows
private theorem box30612_8_gram62_right_eq : splitChild? row30612Orientation.signs box30612_8_gram62_run0 0 0 8 10 (-88635463576270) true = box30612_8_gram62_right := by decide +kernel

private def box30612_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram62_left.bind (run row30612Orientation.signs 32 0x6543435153415431312054b853b843b885a7b485216575843164a563546361432143534154313240423032b954b853b843b8b4a885a7b4a7428792a675a874a88297a387a28792a6))).map Grid.toRows)
private def box30612_8_gram63_run0 : Option (Grid 12) := box30612_8_gram63_run0Rows.map Grid.ofRows
private theorem box30612_8_gram63_run0_eq : (box30612_8_gram62_left.bind (run row30612Orientation.signs 32 0x6543435153415431312054b853b843b885a7b485216575843164a563546361432143534154313240423032b954b853b843b8b4a885a7b4a7428792a675a874a88297a387a28792a6)) = box30612_8_gram63_run0 := by decide +kernel

private def box30612_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram63_run0.bind (run row30612Orientation.signs 4 0x6543435153415431))).map Grid.toRows)
private def box30612_8_gram63_run32 : Option (Grid 12) := box30612_8_gram63_run32Rows.map Grid.ofRows
private theorem box30612_8_gram63_run32_eq : (box30612_8_gram63_run0.bind (run row30612Orientation.signs 4 0x6543435153415431)) = box30612_8_gram63_run32 := by decide +kernel

private theorem box30612_8_gram63_run : box30612_8_gram62_left.bind (run row30612Orientation.signs 36 0x6543435153415431312054b853b843b885a7b485216575843164a563546361432143534154313240423032b954b853b843b8b4a885a7b4a7428792a675a874a88297a387a28792a6) = box30612_8_gram63_run32 :=
  run_from_eq row30612Orientation.signs 32 4 0x6543435153415431312054b853b843b885a7b485216575843164a563546361432143534154313240423032b954b853b843b8b4a885a7b4a7428792a675a874a88297a387a28792a6 box30612_8_gram63_run0_eq (box30612_8_gram63_run32_eq)

def box30612_8_gram63 : Tree 12 := .close 36 0x6543435153415431312054b853b843b885a7b485216575843164a563546361432143534154313240423032b954b853b843b8b4a885a7b4a7428792a675a874a88297a387a28792a6
private theorem box30612_8_gram63_checked : box30612_8_gram63.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram63_run (by decide +kernel)

private def box30612_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram62_right.bind (run row30612Orientation.signs 13 0x5431316053ba63b9b6a9a5b854b843b8b4a8ba98b69886a7a387))).map Grid.toRows)
private def box30612_8_gram64_run0 : Option (Grid 12) := box30612_8_gram64_run0Rows.map Grid.ofRows
private theorem box30612_8_gram64_run0_eq : (box30612_8_gram62_right.bind (run row30612Orientation.signs 13 0x5431316053ba63b9b6a9a5b854b843b8b4a8ba98b69886a7a387)) = box30612_8_gram64_run0 := by decide +kernel

private theorem box30612_8_gram64_run : box30612_8_gram62_right.bind (run row30612Orientation.signs 13 0x5431316053ba63b9b6a9a5b854b843b8b4a8ba98b69886a7a387) = box30612_8_gram64_run0 :=
  box30612_8_gram64_run0_eq

def box30612_8_gram64 : Tree 12 := .close 13 0x5431316053ba63b9b6a9a5b854b843b8b4a8ba98b69886a7a387
private theorem box30612_8_gram64_checked : box30612_8_gram64.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram64_run (by decide +kernel)

def box30612_8_gram62 : Tree 12 := .split 25 0xa2877684316086b963b9b68363b982b986a792a67684b68386b963b9739886a7a287b695768486b973b982b995b8b3988297 8 10 (-88635463576270) box30612_8_gram63 box30612_8_gram64
private theorem box30612_8_gram62_checked : box30612_8_gram62.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram62_run box30612_8_gram62_left_eq box30612_8_gram62_right_eq box30612_8_gram63_checked box30612_8_gram64_checked

private def box30612_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram61_right.bind (run row30612Orientation.signs 14 0x8160806386a7a16376a2316086b963b9a287b69582b995b8b398a398))).map Grid.toRows)
private def box30612_8_gram65_run0 : Option (Grid 12) := box30612_8_gram65_run0Rows.map Grid.ofRows
private theorem box30612_8_gram65_run0_eq : (box30612_8_gram61_right.bind (run row30612Orientation.signs 14 0x8160806386a7a16376a2316086b963b9a287b69582b995b8b398a398)) = box30612_8_gram65_run0 := by decide +kernel

private theorem box30612_8_gram65_run : box30612_8_gram61_right.bind (run row30612Orientation.signs 14 0x8160806386a7a16376a2316086b963b9a287b69582b995b8b398a398) = box30612_8_gram65_run0 :=
  box30612_8_gram65_run0_eq

private def box30612_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram65_run0 0 0 8 10 (-88635463576270) false).map Grid.toRows)
private def box30612_8_gram65_left : Option (Grid 12) := box30612_8_gram65_leftRows.map Grid.ofRows
private theorem box30612_8_gram65_left_eq : splitChild? row30612Orientation.signs box30612_8_gram65_run0 0 0 8 10 (-88635463576270) false = box30612_8_gram65_left := by decide +kernel

private def box30612_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram65_run0 0 0 8 10 (-88635463576270) true).map Grid.toRows)
private def box30612_8_gram65_right : Option (Grid 12) := box30612_8_gram65_rightRows.map Grid.ofRows
private theorem box30612_8_gram65_right_eq : splitChild? row30612Orientation.signs box30612_8_gram65_run0 0 0 8 10 (-88635463576270) true = box30612_8_gram65_right := by decide +kernel

private def box30612_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram65_left.bind (run row30612Orientation.signs 32 0x4321423021303120321032b943b831b8b4a821b7b4a7429792a6a295b17581a471a4a184b1a3a16381637153615395a2537195b853b8b7a875a894a874a873a8a39886a785a7a28771a4a184))).map Grid.toRows)
private def box30612_8_gram66_run0 : Option (Grid 12) := box30612_8_gram66_run0Rows.map Grid.ofRows
private theorem box30612_8_gram66_run0_eq : (box30612_8_gram65_left.bind (run row30612Orientation.signs 32 0x4321423021303120321032b943b831b8b4a821b7b4a7429792a6a295b17581a471a4a184b1a3a16381637153615395a2537195b853b8b7a875a894a874a873a8a39886a785a7a28771a4a184)) = box30612_8_gram66_run0 := by decide +kernel

private def box30612_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram66_run0.bind (run row30612Orientation.signs 6 0x4321423021303120321032b9))).map Grid.toRows)
private def box30612_8_gram66_run32 : Option (Grid 12) := box30612_8_gram66_run32Rows.map Grid.ofRows
private theorem box30612_8_gram66_run32_eq : (box30612_8_gram66_run0.bind (run row30612Orientation.signs 6 0x4321423021303120321032b9)) = box30612_8_gram66_run32 := by decide +kernel

private theorem box30612_8_gram66_run : box30612_8_gram65_left.bind (run row30612Orientation.signs 38 0x4321423021303120321032b943b831b8b4a821b7b4a7429792a6a295b17581a471a4a184b1a3a16381637153615395a2537195b853b8b7a875a894a874a873a8a39886a785a7a28771a4a184) = box30612_8_gram66_run32 :=
  run_from_eq row30612Orientation.signs 32 6 0x4321423021303120321032b943b831b8b4a821b7b4a7429792a6a295b17581a471a4a184b1a3a16381637153615395a2537195b853b8b7a875a894a874a873a8a39886a785a7a28771a4a184 box30612_8_gram66_run0_eq (box30612_8_gram66_run32_eq)

def box30612_8_gram66 : Tree 12 := .close 38 0x4321423021303120321032b943b831b8b4a821b7b4a7429792a6a295b17581a471a4a184b1a3a16381637153615395a2537195b853b8b7a875a894a874a873a8a39886a785a7a28771a4a184
private theorem box30612_8_gram66_checked : box30612_8_gram66.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram65_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram66_run (by decide +kernel)

private def box30612_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram65_right.bind (run row30612Orientation.signs 15 0x61545463645361435341543154b853b843b8b4a885a7b4a77562b7a876a8))).map Grid.toRows)
private def box30612_8_gram67_run0 : Option (Grid 12) := box30612_8_gram67_run0Rows.map Grid.ofRows
private theorem box30612_8_gram67_run0_eq : (box30612_8_gram65_right.bind (run row30612Orientation.signs 15 0x61545463645361435341543154b853b843b8b4a885a7b4a77562b7a876a8)) = box30612_8_gram67_run0 := by decide +kernel

private theorem box30612_8_gram67_run : box30612_8_gram65_right.bind (run row30612Orientation.signs 15 0x61545463645361435341543154b853b843b8b4a885a7b4a77562b7a876a8) = box30612_8_gram67_run0 :=
  box30612_8_gram67_run0_eq

def box30612_8_gram67 : Tree 12 := .close 15 0x61545463645361435341543154b853b843b8b4a885a7b4a77562b7a876a8
private theorem box30612_8_gram67_checked : box30612_8_gram67.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram67_run (by decide +kernel)

def box30612_8_gram65 : Tree 12 := .split 14 0x8160806386a7a16376a2316086b963b9a287b69582b995b8b398a398 8 10 (-88635463576270) box30612_8_gram66 box30612_8_gram67
private theorem box30612_8_gram65_checked : box30612_8_gram65.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram61_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram65_run box30612_8_gram65_left_eq box30612_8_gram65_right_eq box30612_8_gram66_checked box30612_8_gram67_checked

def box30612_8_gram61 : Tree 12 := .split 8 0xb69595b8b4a785bab7a874a885a782a7 8 9 (103456097360774) box30612_8_gram62 box30612_8_gram65
private theorem box30612_8_gram61_checked : box30612_8_gram61.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram60_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram61_run box30612_8_gram61_left_eq box30612_8_gram61_right_eq box30612_8_gram62_checked box30612_8_gram65_checked

private def box30612_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram60_right.bind (run row30612Orientation.signs 7 0xb4a754a7b68385bab7a874a886a4))).map Grid.toRows)
private def box30612_8_gram68_run0 : Option (Grid 12) := box30612_8_gram68_run0Rows.map Grid.ofRows
private theorem box30612_8_gram68_run0_eq : (box30612_8_gram60_right.bind (run row30612Orientation.signs 7 0xb4a754a7b68385bab7a874a886a4)) = box30612_8_gram68_run0 := by decide +kernel

private theorem box30612_8_gram68_run : box30612_8_gram60_right.bind (run row30612Orientation.signs 7 0xb4a754a7b68385bab7a874a886a4) = box30612_8_gram68_run0 :=
  box30612_8_gram68_run0_eq

private def box30612_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram68_run0 0 0 8 9 (103456097360774) false).map Grid.toRows)
private def box30612_8_gram68_left : Option (Grid 12) := box30612_8_gram68_leftRows.map Grid.ofRows
private theorem box30612_8_gram68_left_eq : splitChild? row30612Orientation.signs box30612_8_gram68_run0 0 0 8 9 (103456097360774) false = box30612_8_gram68_left := by decide +kernel

private def box30612_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram68_run0 0 0 8 9 (103456097360774) true).map Grid.toRows)
private def box30612_8_gram68_right : Option (Grid 12) := box30612_8_gram68_rightRows.map Grid.ofRows
private theorem box30612_8_gram68_right_eq : splitChild? row30612Orientation.signs box30612_8_gram68_run0 0 0 8 9 (103456097360774) true = box30612_8_gram68_right := by decide +kernel

private def box30612_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram68_left.bind (run row30612Orientation.signs 20 0x738575625341316076ba85ba76b973b9b6a976a963a954b8a3b853b843b8b7a897a8b4a8ba98b398))).map Grid.toRows)
private def box30612_8_gram69_run0 : Option (Grid 12) := box30612_8_gram69_run0Rows.map Grid.ofRows
private theorem box30612_8_gram69_run0_eq : (box30612_8_gram68_left.bind (run row30612Orientation.signs 20 0x738575625341316076ba85ba76b973b9b6a976a963a954b8a3b853b843b8b7a897a8b4a8ba98b398)) = box30612_8_gram69_run0 := by decide +kernel

private theorem box30612_8_gram69_run : box30612_8_gram68_left.bind (run row30612Orientation.signs 20 0x738575625341316076ba85ba76b973b9b6a976a963a954b8a3b853b843b8b7a897a8b4a8ba98b398) = box30612_8_gram69_run0 :=
  box30612_8_gram69_run0_eq

def box30612_8_gram69 : Tree 12 := .close 20 0x738575625341316076ba85ba76b973b9b6a976a963a954b8a3b853b843b8b7a897a8b4a8ba98b398
private theorem box30612_8_gram69_checked : box30612_8_gram69.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram69_run (by decide +kernel)

private def box30612_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram68_right.bind (run row30612Orientation.signs 12 0x316086b963b9b68363b986a7768486b9b64343b8b498b398))).map Grid.toRows)
private def box30612_8_gram70_run0 : Option (Grid 12) := box30612_8_gram70_run0Rows.map Grid.ofRows
private theorem box30612_8_gram70_run0_eq : (box30612_8_gram68_right.bind (run row30612Orientation.signs 12 0x316086b963b9b68363b986a7768486b9b64343b8b498b398)) = box30612_8_gram70_run0 := by decide +kernel

private theorem box30612_8_gram70_run : box30612_8_gram68_right.bind (run row30612Orientation.signs 12 0x316086b963b9b68363b986a7768486b9b64343b8b498b398) = box30612_8_gram70_run0 :=
  box30612_8_gram70_run0_eq

private def box30612_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram70_run0 0 0 8 10 (-77951992372148) false).map Grid.toRows)
private def box30612_8_gram70_left : Option (Grid 12) := box30612_8_gram70_leftRows.map Grid.ofRows
private theorem box30612_8_gram70_left_eq : splitChild? row30612Orientation.signs box30612_8_gram70_run0 0 0 8 10 (-77951992372148) false = box30612_8_gram70_left := by decide +kernel

private def box30612_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram70_run0 0 0 8 10 (-77951992372148) true).map Grid.toRows)
private def box30612_8_gram70_right : Option (Grid 12) := box30612_8_gram70_rightRows.map Grid.ofRows
private theorem box30612_8_gram70_right_eq : splitChild? row30612Orientation.signs box30612_8_gram70_run0 0 0 8 10 (-77951992372148) true = box30612_8_gram70_right := by decide +kernel

private def box30612_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram70_left.bind (run row30612Orientation.signs 8 0x3165536461435341543153b843b8b4a8))).map Grid.toRows)
private def box30612_8_gram71_run0 : Option (Grid 12) := box30612_8_gram71_run0Rows.map Grid.ofRows
private theorem box30612_8_gram71_run0_eq : (box30612_8_gram70_left.bind (run row30612Orientation.signs 8 0x3165536461435341543153b843b8b4a8)) = box30612_8_gram71_run0 := by decide +kernel

private theorem box30612_8_gram71_run : box30612_8_gram70_left.bind (run row30612Orientation.signs 8 0x3165536461435341543153b843b8b4a8) = box30612_8_gram71_run0 :=
  box30612_8_gram71_run0_eq

def box30612_8_gram71 : Tree 12 := .close 8 0x3165536461435341543153b843b8b4a8
private theorem box30612_8_gram71_checked : box30612_8_gram71.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram71_run (by decide +kernel)

private def box30612_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram70_right.bind (run row30612Orientation.signs 14 0x654353415431316053ba63b9b6a9a5b854b8a3b843b8b4a8ba98b698))).map Grid.toRows)
private def box30612_8_gram72_run0 : Option (Grid 12) := box30612_8_gram72_run0Rows.map Grid.ofRows
private theorem box30612_8_gram72_run0_eq : (box30612_8_gram70_right.bind (run row30612Orientation.signs 14 0x654353415431316053ba63b9b6a9a5b854b8a3b843b8b4a8ba98b698)) = box30612_8_gram72_run0 := by decide +kernel

private theorem box30612_8_gram72_run : box30612_8_gram70_right.bind (run row30612Orientation.signs 14 0x654353415431316053ba63b9b6a9a5b854b8a3b843b8b4a8ba98b698) = box30612_8_gram72_run0 :=
  box30612_8_gram72_run0_eq

def box30612_8_gram72 : Tree 12 := .close 14 0x654353415431316053ba63b9b6a9a5b854b8a3b843b8b4a8ba98b698
private theorem box30612_8_gram72_checked : box30612_8_gram72.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram72_run (by decide +kernel)

def box30612_8_gram70 : Tree 12 := .split 12 0x316086b963b9b68363b986a7768486b9b64343b8b498b398 8 10 (-77951992372148) box30612_8_gram71 box30612_8_gram72
private theorem box30612_8_gram70_checked : box30612_8_gram70.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram70_run box30612_8_gram70_left_eq box30612_8_gram70_right_eq box30612_8_gram71_checked box30612_8_gram72_checked

def box30612_8_gram68 : Tree 12 := .split 7 0xb4a754a7b68385bab7a874a886a4 8 9 (103456097360774) box30612_8_gram69 box30612_8_gram70
private theorem box30612_8_gram68_checked : box30612_8_gram68.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram68_run box30612_8_gram68_left_eq box30612_8_gram68_right_eq box30612_8_gram69_checked box30612_8_gram70_checked

def box30612_8_gram60 : Tree 12 := .split 2 0x86b9b398 8 10 (-83293727974209) box30612_8_gram61 box30612_8_gram68
private theorem box30612_8_gram60_checked : box30612_8_gram60.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram60_run box30612_8_gram60_left_eq box30612_8_gram60_right_eq box30612_8_gram61_checked box30612_8_gram68_checked

def box30612_8_gram56 : Tree 12 := .split 1 0x85a7 8 9 (92944708016892) box30612_8_gram57 box30612_8_gram60
theorem box30612_8_gram56_checked : box30612_8_gram56.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram56_run box30612_8_gram56_left_eq box30612_8_gram56_right_eq box30612_8_gram57_checked box30612_8_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
