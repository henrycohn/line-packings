module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram3_right.bind (run row30498Orientation.signs 18 0xa27676a2a27676a250a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_8_gram55_run0 : Option (Grid 12) := box30498_8_gram55_run0Rows.map Grid.ofRows
private theorem box30498_8_gram55_run0_eq : (box30498_8_gram3_right.bind (run row30498Orientation.signs 18 0xa27676a2a27676a250a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_8_gram55_run0 := by decide +kernel

private theorem box30498_8_gram55_run : box30498_8_gram3_right.bind (run row30498Orientation.signs 18 0xa27676a2a27676a250a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_8_gram55_run0 :=
  box30498_8_gram55_run0_eq

private def box30498_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram55_run0 0 0 5 10 (60887503889422) false).map Grid.toRows)
private def box30498_8_gram55_left : Option (Grid 12) := box30498_8_gram55_leftRows.map Grid.ofRows
private theorem box30498_8_gram55_left_eq : splitChild? row30498Orientation.signs box30498_8_gram55_run0 0 0 5 10 (60887503889422) false = box30498_8_gram55_left := by decide +kernel

private def box30498_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram55_run0 0 0 5 10 (60887503889422) true).map Grid.toRows)
private def box30498_8_gram55_right : Option (Grid 12) := box30498_8_gram55_rightRows.map Grid.ofRows
private theorem box30498_8_gram55_right_eq : splitChild? row30498Orientation.signs box30498_8_gram55_run0 0 0 5 10 (60887503889422) true = box30498_8_gram55_right := by decide +kernel

private def box30498_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram55_left.bind (run row30498Orientation.signs 32 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b76121507120549774a5a975b175917565a270a250a2a0827562615254712150712095b7b7a6a276b76576a265a270a250a2a082ba62b76275622150a276b26576a265a250a265a0))).map Grid.toRows)
private def box30498_8_gram56_run0 : Option (Grid 12) := box30498_8_gram56_run0Rows.map Grid.ofRows
private theorem box30498_8_gram56_run0_eq : (box30498_8_gram55_left.bind (run row30498Orientation.signs 32 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b76121507120549774a5a975b175917565a270a250a2a0827562615254712150712095b7b7a6a276b76576a265a270a250a2a082ba62b76275622150a276b26576a265a250a265a0)) = box30498_8_gram56_run0 := by decide +kernel

private def box30498_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram56_run0.bind (run row30498Orientation.signs 21 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b761215071205497))).map Grid.toRows)
private def box30498_8_gram56_run32 : Option (Grid 12) := box30498_8_gram56_run32Rows.map Grid.ofRows
private theorem box30498_8_gram56_run32_eq : (box30498_8_gram56_run0.bind (run row30498Orientation.signs 21 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b761215071205497)) = box30498_8_gram56_run32 := by decide +kernel

private theorem box30498_8_gram56_run : box30498_8_gram55_left.bind (run row30498Orientation.signs 53 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b76121507120549774a5a975b175917565a270a250a2a0827562615254712150712095b7b7a6a276b76576a265a270a250a2a082ba62b76275622150a276b26576a265a250a265a0) = box30498_8_gram56_run32 :=
  run_from_eq row30498Orientation.signs 32 21 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b76121507120549774a5a975b175917565a270a250a2a0827562615254712150712095b7b7a6a276b76576a265a270a250a2a082ba62b76275622150a276b26576a265a250a265a0 box30498_8_gram56_run0_eq (box30498_8_gram56_run32_eq)

def box30498_8_gram56 : Tree 12 := .close 53 0xb276b795b275b2659574b7915471712071b995b774a5b76591a4a1947562a1525471b76121507120549774a5a975b175917565a270a250a2a0827562615254712150712095b7b7a6a276b76576a265a270a250a2a082ba62b76275622150a276b26576a265a250a265a0
private theorem box30498_8_gram56_checked : box30498_8_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram56_run (by decide +kernel)

private def box30498_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram55_right.bind (run row30498Orientation.signs 19 0x54717120a27676a270a27562215065a250a2a082b76265a7a276b265807387a276a275a265a2))).map Grid.toRows)
private def box30498_8_gram57_run0 : Option (Grid 12) := box30498_8_gram57_run0Rows.map Grid.ofRows
private theorem box30498_8_gram57_run0_eq : (box30498_8_gram55_right.bind (run row30498Orientation.signs 19 0x54717120a27676a270a27562215065a250a2a082b76265a7a276b265807387a276a275a265a2)) = box30498_8_gram57_run0 := by decide +kernel

private theorem box30498_8_gram57_run : box30498_8_gram55_right.bind (run row30498Orientation.signs 19 0x54717120a27676a270a27562215065a250a2a082b76265a7a276b265807387a276a275a265a2) = box30498_8_gram57_run0 :=
  box30498_8_gram57_run0_eq

private def box30498_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram57_run0 0 0 5 10 (80215738635087) false).map Grid.toRows)
private def box30498_8_gram57_left : Option (Grid 12) := box30498_8_gram57_leftRows.map Grid.ofRows
private theorem box30498_8_gram57_left_eq : splitChild? row30498Orientation.signs box30498_8_gram57_run0 0 0 5 10 (80215738635087) false = box30498_8_gram57_left := by decide +kernel

private def box30498_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram57_run0 0 0 5 10 (80215738635087) true).map Grid.toRows)
private def box30498_8_gram57_right : Option (Grid 12) := box30498_8_gram57_rightRows.map Grid.ofRows
private theorem box30498_8_gram57_right_eq : splitChild? row30498Orientation.signs box30498_8_gram57_run0 0 0 5 10 (80215738635087) true = box30498_8_gram57_right := by decide +kernel

private def box30498_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram57_left.bind (run row30498Orientation.signs 17 0x21b521a5b1a4a154b4a2ba62a1524251215054b7b49774a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_8_gram58_run0 : Option (Grid 12) := box30498_8_gram58_run0Rows.map Grid.ofRows
private theorem box30498_8_gram58_run0_eq : (box30498_8_gram57_left.bind (run row30498Orientation.signs 17 0x21b521a5b1a4a154b4a2ba62a1524251215054b7b49774a5b765b26575a265a250a2)) = box30498_8_gram58_run0 := by decide +kernel

private theorem box30498_8_gram58_run : box30498_8_gram57_left.bind (run row30498Orientation.signs 17 0x21b521a5b1a4a154b4a2ba62a1524251215054b7b49774a5b765b26575a265a250a2) = box30498_8_gram58_run0 :=
  box30498_8_gram58_run0_eq

def box30498_8_gram58 : Tree 12 := .close 17 0x21b521a5b1a4a154b4a2ba62a1524251215054b7b49774a5b765b26575a265a250a2
private theorem box30498_8_gram58_checked : box30498_8_gram58.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram58_run (by decide +kernel)

private def box30498_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram57_right.bind (run row30498Orientation.signs 32 0xa042405142a050a8549774a542a540a5a054807370a240a2a0825471425140515041712095b7549742a540a5807387a270a250a2a082b76275624051215095b754b7b49782a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_8_gram59_run0 : Option (Grid 12) := box30498_8_gram59_run0Rows.map Grid.ofRows
private theorem box30498_8_gram59_run0_eq : (box30498_8_gram57_right.bind (run row30498Orientation.signs 32 0xa042405142a050a8549774a542a540a5a054807370a240a2a0825471425140515041712095b7549742a540a5807387a270a250a2a082b76275624051215095b754b7b49782a5b765b26575a265a250a2)) = box30498_8_gram59_run0 := by decide +kernel

private def box30498_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram59_run0.bind (run row30498Orientation.signs 8 0xa042405142a050a8549774a542a540a5))).map Grid.toRows)
private def box30498_8_gram59_run32 : Option (Grid 12) := box30498_8_gram59_run32Rows.map Grid.ofRows
private theorem box30498_8_gram59_run32_eq : (box30498_8_gram59_run0.bind (run row30498Orientation.signs 8 0xa042405142a050a8549774a542a540a5)) = box30498_8_gram59_run32 := by decide +kernel

private theorem box30498_8_gram59_run : box30498_8_gram57_right.bind (run row30498Orientation.signs 40 0xa042405142a050a8549774a542a540a5a054807370a240a2a0825471425140515041712095b7549742a540a5807387a270a250a2a082b76275624051215095b754b7b49782a5b765b26575a265a250a2) = box30498_8_gram59_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0xa042405142a050a8549774a542a540a5a054807370a240a2a0825471425140515041712095b7549742a540a5807387a270a250a2a082b76275624051215095b754b7b49782a5b765b26575a265a250a2 box30498_8_gram59_run0_eq (box30498_8_gram59_run32_eq)

def box30498_8_gram59 : Tree 12 := .close 40 0xa042405142a050a8549774a542a540a5a054807370a240a2a0825471425140515041712095b7549742a540a5807387a270a250a2a082b76275624051215095b754b7b49782a5b765b26575a265a250a2
private theorem box30498_8_gram59_checked : box30498_8_gram59.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram59_run (by decide +kernel)

def box30498_8_gram57 : Tree 12 := .split 19 0x54717120a27676a270a27562215065a250a2a082b76265a7a276b265807387a276a275a265a2 5 10 (80215738635087) box30498_8_gram58 box30498_8_gram59
private theorem box30498_8_gram57_checked : box30498_8_gram57.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram55_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram57_run box30498_8_gram57_left_eq box30498_8_gram57_right_eq box30498_8_gram58_checked box30498_8_gram59_checked

def box30498_8_gram55 : Tree 12 := .split 18 0xa27676a2a27676a250a2a27676a2a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (60887503889422) box30498_8_gram56 box30498_8_gram57
theorem box30498_8_gram55_checked : box30498_8_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram55_run box30498_8_gram55_left_eq box30498_8_gram55_right_eq box30498_8_gram56_checked box30498_8_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
