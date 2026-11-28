module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_0_gram104_run : box12133_0_gram56_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram56_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram56_right

private def box12133_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram56_right 0 0 1 8 (157739010438956) false).map Grid.toRows)
private def box12133_0_gram104_left : Option (Grid 12) := box12133_0_gram104_leftRows.map Grid.ofRows
private theorem box12133_0_gram104_left_eq : splitChild? row12133Orientation.signs box12133_0_gram56_right 0 0 1 8 (157739010438956) false = box12133_0_gram104_left := by decide +kernel

private def box12133_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram56_right 0 0 1 8 (157739010438956) true).map Grid.toRows)
private def box12133_0_gram104_right : Option (Grid 12) := box12133_0_gram104_rightRows.map Grid.ofRows
private theorem box12133_0_gram104_right_eq : splitChild? row12133Orientation.signs box12133_0_gram56_right 0 0 1 8 (157739010438956) true = box12133_0_gram104_right := by decide +kernel

private theorem box12133_0_gram105_run : box12133_0_gram104_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram104_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram104_left

private def box12133_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram104_left 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram105_left : Option (Grid 12) := box12133_0_gram105_leftRows.map Grid.ofRows
private theorem box12133_0_gram105_left_eq : splitChild? row12133Orientation.signs box12133_0_gram104_left 0 0 4 8 (53233834805465) false = box12133_0_gram105_left := by decide +kernel

private def box12133_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram104_left 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram105_right : Option (Grid 12) := box12133_0_gram105_rightRows.map Grid.ofRows
private theorem box12133_0_gram105_right_eq : splitChild? row12133Orientation.signs box12133_0_gram104_left 0 0 4 8 (53233834805465) true = box12133_0_gram105_right := by decide +kernel

private def box12133_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram105_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_0_gram106_run0 : Option (Grid 12) := box12133_0_gram106_run0Rows.map Grid.ofRows
private theorem box12133_0_gram106_run0_eq : (box12133_0_gram105_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_0_gram106_run0 := by decide +kernel

private theorem box12133_0_gram106_run : box12133_0_gram105_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_0_gram106_run0 :=
  box12133_0_gram106_run0_eq

private def box12133_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram106_left : Option (Grid 12) := box12133_0_gram106_leftRows.map Grid.ofRows
private theorem box12133_0_gram106_left_eq : splitChild? row12133Orientation.signs box12133_0_gram106_run0 0 0 1 10 (85065168438236) false = box12133_0_gram106_left := by decide +kernel

private def box12133_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram106_right : Option (Grid 12) := box12133_0_gram106_rightRows.map Grid.ofRows
private theorem box12133_0_gram106_right_eq : splitChild? row12133Orientation.signs box12133_0_gram106_run0 0 0 1 10 (85065168438236) true = box12133_0_gram106_right := by decide +kernel

private theorem box12133_0_gram107_run : box12133_0_gram106_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram106_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram106_left

private def box12133_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_left 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram107_left : Option (Grid 12) := box12133_0_gram107_leftRows.map Grid.ofRows
private theorem box12133_0_gram107_left_eq : splitChild? row12133Orientation.signs box12133_0_gram106_left 0 0 1 8 (134529856135711) false = box12133_0_gram107_left := by decide +kernel

private def box12133_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_left 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram107_right : Option (Grid 12) := box12133_0_gram107_rightRows.map Grid.ofRows
private theorem box12133_0_gram107_right_eq : splitChild? row12133Orientation.signs box12133_0_gram106_left 0 0 1 8 (134529856135711) true = box12133_0_gram107_right := by decide +kernel

private def box12133_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram107_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031))).map Grid.toRows)
private def box12133_0_gram108_run0 : Option (Grid 12) := box12133_0_gram108_run0Rows.map Grid.ofRows
private theorem box12133_0_gram108_run0_eq : (box12133_0_gram107_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031)) = box12133_0_gram108_run0 := by decide +kernel

private theorem box12133_0_gram108_run : box12133_0_gram107_left.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384938143818031) = box12133_0_gram108_run0 :=
  box12133_0_gram108_run0_eq

private def box12133_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram108_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram108_left : Option (Grid 12) := box12133_0_gram108_leftRows.map Grid.ofRows
private theorem box12133_0_gram108_left_eq : splitChild? row12133Orientation.signs box12133_0_gram108_run0 0 0 4 8 (33421856439687) false = box12133_0_gram108_left := by decide +kernel

private def box12133_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram108_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram108_right : Option (Grid 12) := box12133_0_gram108_rightRows.map Grid.ofRows
private theorem box12133_0_gram108_right_eq : splitChild? row12133Orientation.signs box12133_0_gram108_run0 0 0 4 8 (33421856439687) true = box12133_0_gram108_right := by decide +kernel

private def box12133_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram108_left.bind (run row12133Orientation.signs 32 0xb3212130321021a442b342103210b2312130321021baba85a285b5a1824042a5ba8554b8b58051a950a9b39851a4ba819381a941a041421051b8b4985498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_0_gram109_run0 : Option (Grid 12) := box12133_0_gram109_run0Rows.map Grid.ofRows
private theorem box12133_0_gram109_run0_eq : (box12133_0_gram108_left.bind (run row12133Orientation.signs 32 0xb3212130321021a442b342103210b2312130321021baba85a285b5a1824042a5ba8554b8b58051a950a9b39851a4ba819381a941a041421051b8b4985498b198b09893849184908443814081a841)) = box12133_0_gram109_run0 := by decide +kernel

private def box12133_0_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram109_run0.bind (run row12133Orientation.signs 7 0xb3212130321021a442b342103210))).map Grid.toRows)
private def box12133_0_gram109_run32 : Option (Grid 12) := box12133_0_gram109_run32Rows.map Grid.ofRows
private theorem box12133_0_gram109_run32_eq : (box12133_0_gram109_run0.bind (run row12133Orientation.signs 7 0xb3212130321021a442b342103210)) = box12133_0_gram109_run32 := by decide +kernel

private theorem box12133_0_gram109_run : box12133_0_gram108_left.bind (run row12133Orientation.signs 39 0xb3212130321021a442b342103210b2312130321021baba85a285b5a1824042a5ba8554b8b58051a950a9b39851a4ba819381a941a041421051b8b4985498b198b09893849184908443814081a841) = box12133_0_gram109_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb3212130321021a442b342103210b2312130321021baba85a285b5a1824042a5ba8554b8b58051a950a9b39851a4ba819381a941a041421051b8b4985498b198b09893849184908443814081a841 box12133_0_gram109_run0_eq (box12133_0_gram109_run32_eq)

def box12133_0_gram109 : Tree 12 := .close 39 0xb3212130321021a442b342103210b2312130321021baba85a285b5a1824042a5ba8554b8b58051a950a9b39851a4ba819381a941a041421051b8b4985498b198b09893849184908443814081a841
private theorem box12133_0_gram109_checked : box12133_0_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram108_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram109_run (by decide +kernel)

private def box12133_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram108_right.bind (run row12133Orientation.signs 22 0xb3212130321021baba85b581a251ba4151a951a4b384b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_0_gram110_run0 : Option (Grid 12) := box12133_0_gram110_run0Rows.map Grid.ofRows
private theorem box12133_0_gram110_run0_eq : (box12133_0_gram108_right.bind (run row12133Orientation.signs 22 0xb3212130321021baba85b581a251ba4151a951a4b384b1845183a94154b8b498539893849184ba814381a841)) = box12133_0_gram110_run0 := by decide +kernel

private theorem box12133_0_gram110_run : box12133_0_gram108_right.bind (run row12133Orientation.signs 22 0xb3212130321021baba85b581a251ba4151a951a4b384b1845183a94154b8b498539893849184ba814381a841) = box12133_0_gram110_run0 :=
  box12133_0_gram110_run0_eq

def box12133_0_gram110 : Tree 12 := .close 22 0xb3212130321021baba85b581a251ba4151a951a4b384b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_0_gram110_checked : box12133_0_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram108_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram110_run (by decide +kernel)

def box12133_0_gram108 : Tree 12 := .split 9 0xb580b09890819031b1989384938143818031 4 8 (33421856439687) box12133_0_gram109 box12133_0_gram110
private theorem box12133_0_gram108_checked : box12133_0_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram108_run box12133_0_gram108_left_eq box12133_0_gram108_right_eq box12133_0_gram109_checked box12133_0_gram110_checked

private def box12133_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram107_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_0_gram111_run0 : Option (Grid 12) := box12133_0_gram111_run0Rows.map Grid.ofRows
private theorem box12133_0_gram111_run0_eq : (box12133_0_gram107_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_0_gram111_run0 := by decide +kernel

private theorem box12133_0_gram111_run : box12133_0_gram107_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_0_gram111_run0 :=
  box12133_0_gram111_run0_eq

private def box12133_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram111_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram111_left : Option (Grid 12) := box12133_0_gram111_leftRows.map Grid.ofRows
private theorem box12133_0_gram111_left_eq : splitChild? row12133Orientation.signs box12133_0_gram111_run0 0 0 4 8 (33421856439687) false = box12133_0_gram111_left := by decide +kernel

private def box12133_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram111_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram111_right : Option (Grid 12) := box12133_0_gram111_rightRows.map Grid.ofRows
private theorem box12133_0_gram111_right_eq : splitChild? row12133Orientation.signs box12133_0_gram111_run0 0 0 4 8 (33421856439687) true = box12133_0_gram111_right := by decide +kernel

private def box12133_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram111_left.bind (run row12133Orientation.signs 24 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a493849184908454834081a841))).map Grid.toRows)
private def box12133_0_gram112_run0 : Option (Grid 12) := box12133_0_gram112_run0Rows.map Grid.ofRows
private theorem box12133_0_gram112_run0_eq : (box12133_0_gram111_left.bind (run row12133Orientation.signs 24 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a493849184908454834081a841)) = box12133_0_gram112_run0 := by decide +kernel

private theorem box12133_0_gram112_run : box12133_0_gram111_left.bind (run row12133Orientation.signs 24 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a493849184908454834081a841) = box12133_0_gram112_run0 :=
  box12133_0_gram112_run0_eq

def box12133_0_gram112 : Tree 12 := .close 24 0xb052b2a1b581a25151a950a9b0985098ba85a941a04190314031b58051b8b198b09851a493849184908454834081a841
private theorem box12133_0_gram112_checked : box12133_0_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram111_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram112_run (by decide +kernel)

private def box12133_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram111_right.bind (run row12133Orientation.signs 19 0xb3212130321021baba85b5a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba81a841))).map Grid.toRows)
private def box12133_0_gram113_run0 : Option (Grid 12) := box12133_0_gram113_run0Rows.map Grid.ofRows
private theorem box12133_0_gram113_run0_eq : (box12133_0_gram111_right.bind (run row12133Orientation.signs 19 0xb3212130321021baba85b5a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba81a841)) = box12133_0_gram113_run0 := by decide +kernel

private theorem box12133_0_gram113_run : box12133_0_gram111_right.bind (run row12133Orientation.signs 19 0xb3212130321021baba85b5a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba81a841) = box12133_0_gram113_run0 :=
  box12133_0_gram113_run0_eq

def box12133_0_gram113 : Tree 12 := .close 19 0xb3212130321021baba85b5a1a251ba4151a9ba8551a4b384b1845183a94154b8b498ba81a841
private theorem box12133_0_gram113_checked : box12133_0_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram111_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram113_run (by decide +kernel)

def box12133_0_gram111 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (33421856439687) box12133_0_gram112 box12133_0_gram113
private theorem box12133_0_gram111_checked : box12133_0_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram111_run box12133_0_gram111_left_eq box12133_0_gram111_right_eq box12133_0_gram112_checked box12133_0_gram113_checked

def box12133_0_gram107 : Tree 12 := .split 0 0x0 1 8 (134529856135711) box12133_0_gram108 box12133_0_gram111
private theorem box12133_0_gram107_checked : box12133_0_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram107_run box12133_0_gram107_left_eq box12133_0_gram107_right_eq box12133_0_gram108_checked box12133_0_gram111_checked

private theorem box12133_0_gram114_run : box12133_0_gram106_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram106_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram106_right

private def box12133_0_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_right 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram114_left : Option (Grid 12) := box12133_0_gram114_leftRows.map Grid.ofRows
private theorem box12133_0_gram114_left_eq : splitChild? row12133Orientation.signs box12133_0_gram106_right 0 0 1 8 (134529856135711) false = box12133_0_gram114_left := by decide +kernel

private def box12133_0_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram106_right 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram114_right : Option (Grid 12) := box12133_0_gram114_rightRows.map Grid.ofRows
private theorem box12133_0_gram114_right_eq : splitChild? row12133Orientation.signs box12133_0_gram106_right 0 0 1 8 (134529856135711) true = box12133_0_gram114_right := by decide +kernel

private def box12133_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram114_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_0_gram115_run0 : Option (Grid 12) := box12133_0_gram115_run0Rows.map Grid.ofRows
private theorem box12133_0_gram115_run0_eq : (box12133_0_gram114_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_0_gram115_run0 := by decide +kernel

private theorem box12133_0_gram115_run : box12133_0_gram114_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_0_gram115_run0 :=
  box12133_0_gram115_run0_eq

private def box12133_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram115_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram115_left : Option (Grid 12) := box12133_0_gram115_leftRows.map Grid.ofRows
private theorem box12133_0_gram115_left_eq : splitChild? row12133Orientation.signs box12133_0_gram115_run0 0 0 4 8 (33421856439687) false = box12133_0_gram115_left := by decide +kernel

private def box12133_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram115_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram115_right : Option (Grid 12) := box12133_0_gram115_rightRows.map Grid.ofRows
private theorem box12133_0_gram115_right_eq : splitChild? row12133Orientation.signs box12133_0_gram115_run0 0 0 4 8 (33421856439687) true = box12133_0_gram115_right := by decide +kernel

private def box12133_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram115_left.bind (run row12133Orientation.signs 32 0xb32121b0b18021303210b19881a521a551a4b052b2a154b8ba85b581a25151a950a9b39851a49381a941a04151b8b4985498b198b098938491849084ba814081a841))).map Grid.toRows)
private def box12133_0_gram116_run0 : Option (Grid 12) := box12133_0_gram116_run0Rows.map Grid.ofRows
private theorem box12133_0_gram116_run0_eq : (box12133_0_gram115_left.bind (run row12133Orientation.signs 32 0xb32121b0b18021303210b19881a521a551a4b052b2a154b8ba85b581a25151a950a9b39851a49381a941a04151b8b4985498b198b098938491849084ba814081a841)) = box12133_0_gram116_run0 := by decide +kernel

private def box12133_0_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram116_run0.bind (run row12133Orientation.signs 1 0xb321))).map Grid.toRows)
private def box12133_0_gram116_run32 : Option (Grid 12) := box12133_0_gram116_run32Rows.map Grid.ofRows
private theorem box12133_0_gram116_run32_eq : (box12133_0_gram116_run0.bind (run row12133Orientation.signs 1 0xb321)) = box12133_0_gram116_run32 := by decide +kernel

private theorem box12133_0_gram116_run : box12133_0_gram115_left.bind (run row12133Orientation.signs 33 0xb32121b0b18021303210b19881a521a551a4b052b2a154b8ba85b581a25151a950a9b39851a49381a941a04151b8b4985498b198b098938491849084ba814081a841) = box12133_0_gram116_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb32121b0b18021303210b19881a521a551a4b052b2a154b8ba85b581a25151a950a9b39851a49381a941a04151b8b4985498b198b098938491849084ba814081a841 box12133_0_gram116_run0_eq (box12133_0_gram116_run32_eq)

def box12133_0_gram116 : Tree 12 := .close 33 0xb32121b0b18021303210b19881a521a551a4b052b2a154b8ba85b581a25151a950a9b39851a49381a941a04151b8b4985498b198b098938491849084ba814081a841
private theorem box12133_0_gram116_checked : box12133_0_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram115_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram116_run (by decide +kernel)

private def box12133_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b084a941b58054b851b8b498b198b098509891849084ba814081a841))).map Grid.toRows)
private def box12133_0_gram117_run0 : Option (Grid 12) := box12133_0_gram117_run0Rows.map Grid.ofRows
private theorem box12133_0_gram117_run0_eq : (box12133_0_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b084a941b58054b851b8b498b198b098509891849084ba814081a841)) = box12133_0_gram117_run0 := by decide +kernel

private theorem box12133_0_gram117_run : box12133_0_gram115_right.bind (run row12133Orientation.signs 24 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b084a941b58054b851b8b498b198b098509891849084ba814081a841) = box12133_0_gram117_run0 :=
  box12133_0_gram117_run0_eq

def box12133_0_gram117 : Tree 12 := .close 24 0xb052b5a1b2a15081a251ba4151a9ba8551a4b184b084a941b58054b851b8b498b198b098509891849084ba814081a841
private theorem box12133_0_gram117_checked : box12133_0_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram117_run (by decide +kernel)

def box12133_0_gram115 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (33421856439687) box12133_0_gram116 box12133_0_gram117
private theorem box12133_0_gram115_checked : box12133_0_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram114_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram115_run box12133_0_gram115_left_eq box12133_0_gram115_right_eq box12133_0_gram116_checked box12133_0_gram117_checked

private def box12133_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram114_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031))).map Grid.toRows)
private def box12133_0_gram118_run0 : Option (Grid 12) := box12133_0_gram118_run0Rows.map Grid.ofRows
private theorem box12133_0_gram118_run0_eq : (box12133_0_gram114_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031)) = box12133_0_gram118_run0 := by decide +kernel

private theorem box12133_0_gram118_run : box12133_0_gram114_right.bind (run row12133Orientation.signs 12 0xb5805398b09893819081a9419031b1989384918443818031) = box12133_0_gram118_run0 :=
  box12133_0_gram118_run0_eq

private def box12133_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram118_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram118_left : Option (Grid 12) := box12133_0_gram118_leftRows.map Grid.ofRows
private theorem box12133_0_gram118_left_eq : splitChild? row12133Orientation.signs box12133_0_gram118_run0 0 0 4 8 (33421856439687) false = box12133_0_gram118_left := by decide +kernel

private def box12133_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram118_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram118_right : Option (Grid 12) := box12133_0_gram118_rightRows.map Grid.ofRows
private theorem box12133_0_gram118_right_eq : splitChild? row12133Orientation.signs box12133_0_gram118_run0 0 0 4 8 (33421856439687) true = box12133_0_gram118_right := by decide +kernel

private def box12133_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram118_left.bind (run row12133Orientation.signs 14 0x319893855394538454a19381538151a951b8b19851a4938491845483))).map Grid.toRows)
private def box12133_0_gram119_run0 : Option (Grid 12) := box12133_0_gram119_run0Rows.map Grid.ofRows
private theorem box12133_0_gram119_run0_eq : (box12133_0_gram118_left.bind (run row12133Orientation.signs 14 0x319893855394538454a19381538151a951b8b19851a4938491845483)) = box12133_0_gram119_run0 := by decide +kernel

private theorem box12133_0_gram119_run : box12133_0_gram118_left.bind (run row12133Orientation.signs 14 0x319893855394538454a19381538151a951b8b19851a4938491845483) = box12133_0_gram119_run0 :=
  box12133_0_gram119_run0_eq

def box12133_0_gram119 : Tree 12 := .close 14 0x319893855394538454a19381538151a951b8b19851a4938491845483
private theorem box12133_0_gram119_checked : box12133_0_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram119_run (by decide +kernel)

private def box12133_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram118_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a04154b8b49850989084ba814081a841))).map Grid.toRows)
private def box12133_0_gram120_run0 : Option (Grid 12) := box12133_0_gram120_run0Rows.map Grid.ofRows
private theorem box12133_0_gram120_run0_eq : (box12133_0_gram118_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a04154b8b49850989084ba814081a841)) = box12133_0_gram120_run0 := by decide +kernel

private theorem box12133_0_gram120_run : box12133_0_gram118_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a04154b8b49850989084ba814081a841) = box12133_0_gram120_run0 :=
  box12133_0_gram120_run0_eq

def box12133_0_gram120 : Tree 12 := .close 22 0xb052b5a1b2a150a1a251ba4151a9b19891a5ba8551a4b184b0845183a04154b8b49850989084ba814081a841
private theorem box12133_0_gram120_checked : box12133_0_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram118_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram120_run (by decide +kernel)

def box12133_0_gram118 : Tree 12 := .split 12 0xb5805398b09893819081a9419031b1989384918443818031 4 8 (33421856439687) box12133_0_gram119 box12133_0_gram120
private theorem box12133_0_gram118_checked : box12133_0_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram114_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram118_run box12133_0_gram118_left_eq box12133_0_gram118_right_eq box12133_0_gram119_checked box12133_0_gram120_checked

def box12133_0_gram114 : Tree 12 := .split 0 0x0 1 8 (134529856135711) box12133_0_gram115 box12133_0_gram118
private theorem box12133_0_gram114_checked : box12133_0_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram106_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram114_run box12133_0_gram114_left_eq box12133_0_gram114_right_eq box12133_0_gram115_checked box12133_0_gram118_checked

def box12133_0_gram106 : Tree 12 := .split 1 0x9184 1 10 (85065168438236) box12133_0_gram107 box12133_0_gram114
private theorem box12133_0_gram106_checked : box12133_0_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram105_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram106_run box12133_0_gram106_left_eq box12133_0_gram106_right_eq box12133_0_gram107_checked box12133_0_gram114_checked

private def box12133_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram105_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_0_gram121_run0 : Option (Grid 12) := box12133_0_gram121_run0Rows.map Grid.ofRows
private theorem box12133_0_gram121_run0_eq : (box12133_0_gram105_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_0_gram121_run0 := by decide +kernel

private theorem box12133_0_gram121_run : box12133_0_gram105_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_0_gram121_run0 :=
  box12133_0_gram121_run0_eq

private def box12133_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram121_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram121_left : Option (Grid 12) := box12133_0_gram121_leftRows.map Grid.ofRows
private theorem box12133_0_gram121_left_eq : splitChild? row12133Orientation.signs box12133_0_gram121_run0 0 0 1 10 (85065168438236) false = box12133_0_gram121_left := by decide +kernel

private def box12133_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram121_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram121_right : Option (Grid 12) := box12133_0_gram121_rightRows.map Grid.ofRows
private theorem box12133_0_gram121_right_eq : splitChild? row12133Orientation.signs box12133_0_gram121_run0 0 0 1 10 (85065168438236) true = box12133_0_gram121_right := by decide +kernel

private def box12133_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram121_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram122_run0 : Option (Grid 12) := box12133_0_gram122_run0Rows.map Grid.ofRows
private theorem box12133_0_gram122_run0_eq : (box12133_0_gram121_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram122_run0 := by decide +kernel

private theorem box12133_0_gram122_run : box12133_0_gram121_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram122_run0 :=
  box12133_0_gram122_run0_eq

private def box12133_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram122_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram122_left : Option (Grid 12) := box12133_0_gram122_leftRows.map Grid.ofRows
private theorem box12133_0_gram122_left_eq : splitChild? row12133Orientation.signs box12133_0_gram122_run0 0 0 1 8 (134529856135711) false = box12133_0_gram122_left := by decide +kernel

private def box12133_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram122_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram122_right : Option (Grid 12) := box12133_0_gram122_rightRows.map Grid.ofRows
private theorem box12133_0_gram122_right_eq : splitChild? row12133Orientation.signs box12133_0_gram122_run0 0 0 1 8 (134529856135711) true = box12133_0_gram122_right := by decide +kernel

private def box12133_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram122_left.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1a840ba8560b3b243a041b731b5804210b198ba849184b08443814081a8418031))).map Grid.toRows)
private def box12133_0_gram123_run0 : Option (Grid 12) := box12133_0_gram123_run0Rows.map Grid.ofRows
private theorem box12133_0_gram123_run0_eq : (box12133_0_gram122_left.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1a840ba8560b3b243a041b731b5804210b198ba849184b08443814081a8418031)) = box12133_0_gram123_run0 := by decide +kernel

private theorem box12133_0_gram123_run : box12133_0_gram122_left.bind (run row12133Orientation.signs 29 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1a840ba8560b3b243a041b731b5804210b198ba849184b08443814081a8418031) = box12133_0_gram123_run0 :=
  box12133_0_gram123_run0_eq

def box12133_0_gram123 : Tree 12 := .close 29 0x21b02130b120b210321021b772b6b062b7a1b27172b6ba85b7a1a840ba8560b3b243a041b731b5804210b198ba849184b08443814081a8418031
private theorem box12133_0_gram123_checked : box12133_0_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram123_run (by decide +kernel)

private def box12133_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram122_right.bind (run row12133Orientation.signs 32 0xb2a1ba51a25121303210b19821b772b69185b1a451a4b7a1b2a1a25154b8ba8551a4b5a154b8ba8551a4b5a154b8b7a6ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_0_gram124_run0 : Option (Grid 12) := box12133_0_gram124_run0Rows.map Grid.ofRows
private theorem box12133_0_gram124_run0_eq : (box12133_0_gram122_right.bind (run row12133Orientation.signs 32 0xb2a1ba51a25121303210b19821b772b69185b1a451a4b7a1b2a1a25154b8ba8551a4b5a154b8ba8551a4b5a154b8b7a6ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031)) = box12133_0_gram124_run0 := by decide +kernel

private def box12133_0_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram124_run0.bind (run row12133Orientation.signs 8 0xb2a1ba51a25121303210b19821b772b6))).map Grid.toRows)
private def box12133_0_gram124_run32 : Option (Grid 12) := box12133_0_gram124_run32Rows.map Grid.ofRows
private theorem box12133_0_gram124_run32_eq : (box12133_0_gram124_run0.bind (run row12133Orientation.signs 8 0xb2a1ba51a25121303210b19821b772b6)) = box12133_0_gram124_run32 := by decide +kernel

private theorem box12133_0_gram124_run : box12133_0_gram122_right.bind (run row12133Orientation.signs 40 0xb2a1ba51a25121303210b19821b772b69185b1a451a4b7a1b2a1a25154b8ba8551a4b5a154b8ba8551a4b5a154b8b7a6ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031) = box12133_0_gram124_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb2a1ba51a25121303210b19821b772b69185b1a451a4b7a1b2a1a25154b8ba8551a4b5a154b8ba8551a4b5a154b8b7a6ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031 box12133_0_gram124_run0_eq (box12133_0_gram124_run32_eq)

def box12133_0_gram124 : Tree 12 := .close 40 0xb2a1ba51a25121303210b19821b772b69185b1a451a4b7a1b2a1a25154b8ba8551a4b5a154b8ba8551a4b5a154b8b7a6ba85b5a1ba855183ba41b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_0_gram124_checked : box12133_0_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram124_run (by decide +kernel)

def box12133_0_gram122 : Tree 12 := .split 1 0x42a1 1 8 (134529856135711) box12133_0_gram123 box12133_0_gram124
private theorem box12133_0_gram122_checked : box12133_0_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram121_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram122_run box12133_0_gram122_left_eq box12133_0_gram122_right_eq box12133_0_gram123_checked box12133_0_gram124_checked

private theorem box12133_0_gram125_run : box12133_0_gram121_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram121_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram121_right

private def box12133_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram121_right 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram125_left : Option (Grid 12) := box12133_0_gram125_leftRows.map Grid.ofRows
private theorem box12133_0_gram125_left_eq : splitChild? row12133Orientation.signs box12133_0_gram121_right 0 0 1 8 (134529856135711) false = box12133_0_gram125_left := by decide +kernel

private def box12133_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram121_right 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram125_right : Option (Grid 12) := box12133_0_gram125_rightRows.map Grid.ofRows
private theorem box12133_0_gram125_right_eq : splitChild? row12133Orientation.signs box12133_0_gram121_right 0 0 1 8 (134529856135711) true = box12133_0_gram125_right := by decide +kernel

private def box12133_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram125_left.bind (run row12133Orientation.signs 28 0xa072a2b172b1b73121b0b1a4b062b2a1a2515198ba8551a49580a84054b860b39081ba41a041b580b19890b4ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_0_gram126_run0 : Option (Grid 12) := box12133_0_gram126_run0Rows.map Grid.ofRows
private theorem box12133_0_gram126_run0_eq : (box12133_0_gram125_left.bind (run row12133Orientation.signs 28 0xa072a2b172b1b73121b0b1a4b062b2a1a2515198ba8551a49580a84054b860b39081ba41a041b580b19890b4ba849184b0844081a8418031)) = box12133_0_gram126_run0 := by decide +kernel

private theorem box12133_0_gram126_run : box12133_0_gram125_left.bind (run row12133Orientation.signs 28 0xa072a2b172b1b73121b0b1a4b062b2a1a2515198ba8551a49580a84054b860b39081ba41a041b580b19890b4ba849184b0844081a8418031) = box12133_0_gram126_run0 :=
  box12133_0_gram126_run0_eq

def box12133_0_gram126 : Tree 12 := .close 28 0xa072a2b172b1b73121b0b1a4b062b2a1a2515198ba8551a49580a84054b860b39081ba41a041b580b19890b4ba849184b0844081a8418031
private theorem box12133_0_gram126_checked : box12133_0_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram126_run (by decide +kernel)

private def box12133_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram125_right.bind (run row12133Orientation.signs 27 0xb1a2a2b1b2a1ba51a251b19891a5b1a451a454b8ba85b5a1ba855183ba41a941b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_0_gram127_run0 : Option (Grid 12) := box12133_0_gram127_run0Rows.map Grid.ofRows
private theorem box12133_0_gram127_run0_eq : (box12133_0_gram125_right.bind (run row12133Orientation.signs 27 0xb1a2a2b1b2a1ba51a251b19891a5b1a451a454b8ba85b5a1ba855183ba41a941b5805398b198ba8493849184b08443814081a8418031)) = box12133_0_gram127_run0 := by decide +kernel

private theorem box12133_0_gram127_run : box12133_0_gram125_right.bind (run row12133Orientation.signs 27 0xb1a2a2b1b2a1ba51a251b19891a5b1a451a454b8ba85b5a1ba855183ba41a941b5805398b198ba8493849184b08443814081a8418031) = box12133_0_gram127_run0 :=
  box12133_0_gram127_run0_eq

def box12133_0_gram127 : Tree 12 := .close 27 0xb1a2a2b1b2a1ba51a251b19891a5b1a451a454b8ba85b5a1ba855183ba41a941b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_0_gram127_checked : box12133_0_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram127_run (by decide +kernel)

def box12133_0_gram125 : Tree 12 := .split 0 0x0 1 8 (134529856135711) box12133_0_gram126 box12133_0_gram127
private theorem box12133_0_gram125_checked : box12133_0_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram121_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram125_run box12133_0_gram125_left_eq box12133_0_gram125_right_eq box12133_0_gram126_checked box12133_0_gram127_checked

def box12133_0_gram121 : Tree 12 := .split 1 0xb498 1 10 (85065168438236) box12133_0_gram122 box12133_0_gram125
private theorem box12133_0_gram121_checked : box12133_0_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram121_run box12133_0_gram121_left_eq box12133_0_gram121_right_eq box12133_0_gram122_checked box12133_0_gram125_checked

def box12133_0_gram105 : Tree 12 := .split 0 0x0 4 8 (53233834805465) box12133_0_gram106 box12133_0_gram121
private theorem box12133_0_gram105_checked : box12133_0_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram104_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram105_run box12133_0_gram105_left_eq box12133_0_gram105_right_eq box12133_0_gram106_checked box12133_0_gram121_checked

private def box12133_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram104_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_0_gram128_run0 : Option (Grid 12) := box12133_0_gram128_run0Rows.map Grid.ofRows
private theorem box12133_0_gram128_run0_eq : (box12133_0_gram104_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_0_gram128_run0 := by decide +kernel

private theorem box12133_0_gram128_run : box12133_0_gram104_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_0_gram128_run0 :=
  box12133_0_gram128_run0_eq

private def box12133_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram128_run0 0 0 4 8 (58192222200754) false).map Grid.toRows)
private def box12133_0_gram128_left : Option (Grid 12) := box12133_0_gram128_leftRows.map Grid.ofRows
private theorem box12133_0_gram128_left_eq : splitChild? row12133Orientation.signs box12133_0_gram128_run0 0 0 4 8 (58192222200754) false = box12133_0_gram128_left := by decide +kernel

private def box12133_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram128_run0 0 0 4 8 (58192222200754) true).map Grid.toRows)
private def box12133_0_gram128_right : Option (Grid 12) := box12133_0_gram128_rightRows.map Grid.ofRows
private theorem box12133_0_gram128_right_eq : splitChild? row12133Orientation.signs box12133_0_gram128_run0 0 0 4 8 (58192222200754) true = box12133_0_gram128_right := by decide +kernel

private def box12133_0_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram128_left.bind (run row12133Orientation.signs 32 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b85398b19851a4b58054b8b0318031b580b38493845183814343b19381b031b198b384814343b15398b198b384938143818031b18481434381b498918481434381))).map Grid.toRows)
private def box12133_0_gram129_run0 : Option (Grid 12) := box12133_0_gram129_run0Rows.map Grid.ofRows
private theorem box12133_0_gram129_run0_eq : (box12133_0_gram128_left.bind (run row12133Orientation.signs 32 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b85398b19851a4b58054b8b0318031b580b38493845183814343b19381b031b198b384814343b15398b198b384938143818031b18481434381b498918481434381)) = box12133_0_gram129_run0 := by decide +kernel

private def box12133_0_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram129_run0.bind (run row12133Orientation.signs 20 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b8))).map Grid.toRows)
private def box12133_0_gram129_run32 : Option (Grid 12) := box12133_0_gram129_run32Rows.map Grid.ofRows
private theorem box12133_0_gram129_run32_eq : (box12133_0_gram129_run0.bind (run row12133Orientation.signs 20 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b8)) = box12133_0_gram129_run32 := by decide +kernel

private theorem box12133_0_gram129_run : box12133_0_gram128_left.bind (run row12133Orientation.signs 52 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b85398b19851a4b58054b8b0318031b580b38493845183814343b19381b031b198b384814343b15398b198b384938143818031b18481434381b498918481434381) = box12133_0_gram129_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b85398b19851a4b58054b8b0318031b580b38493845183814343b19381b031b198b384814343b15398b198b384938143818031b18481434381b498918481434381 box12133_0_gram129_run0_eq (box12133_0_gram129_run32_eq)

private def box12133_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram129_run32 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram129_left : Option (Grid 12) := box12133_0_gram129_leftRows.map Grid.ofRows
private theorem box12133_0_gram129_left_eq : splitChild? row12133Orientation.signs box12133_0_gram129_run32 0 0 1 10 (85065168438236) false = box12133_0_gram129_left := by decide +kernel

private def box12133_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram129_run32 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram129_right : Option (Grid 12) := box12133_0_gram129_rightRows.map Grid.ofRows
private theorem box12133_0_gram129_right_eq : splitChild? row12133Orientation.signs box12133_0_gram129_run32 0 0 1 10 (85065168438236) true = box12133_0_gram129_right := by decide +kernel

private def box12133_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram129_left.bind (run row12133Orientation.signs 26 0x10b3b052b2a1b5815081ba51a251ba41b54151a9b198509891a5ba8551a4ba94b38443b195a154a19081a951a941a84190318031))).map Grid.toRows)
private def box12133_0_gram130_run0 : Option (Grid 12) := box12133_0_gram130_run0Rows.map Grid.ofRows
private theorem box12133_0_gram130_run0_eq : (box12133_0_gram129_left.bind (run row12133Orientation.signs 26 0x10b3b052b2a1b5815081ba51a251ba41b54151a9b198509891a5ba8551a4ba94b38443b195a154a19081a951a941a84190318031)) = box12133_0_gram130_run0 := by decide +kernel

private theorem box12133_0_gram130_run : box12133_0_gram129_left.bind (run row12133Orientation.signs 26 0x10b3b052b2a1b5815081ba51a251ba41b54151a9b198509891a5ba8551a4ba94b38443b195a154a19081a951a941a84190318031) = box12133_0_gram130_run0 :=
  box12133_0_gram130_run0_eq

def box12133_0_gram130 : Tree 12 := .close 26 0x10b3b052b2a1b5815081ba51a251ba41b54151a9b198509891a5ba8551a4ba94b38443b195a154a19081a951a941a84190318031
private theorem box12133_0_gram130_checked : box12133_0_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram130_run (by decide +kernel)

private def box12133_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram129_right.bind (run row12133Orientation.signs 5 0xa194915454a1a951a941))).map Grid.toRows)
private def box12133_0_gram131_run0 : Option (Grid 12) := box12133_0_gram131_run0Rows.map Grid.ofRows
private theorem box12133_0_gram131_run0_eq : (box12133_0_gram129_right.bind (run row12133Orientation.signs 5 0xa194915454a1a951a941)) = box12133_0_gram131_run0 := by decide +kernel

private theorem box12133_0_gram131_run : box12133_0_gram129_right.bind (run row12133Orientation.signs 5 0xa194915454a1a951a941) = box12133_0_gram131_run0 :=
  box12133_0_gram131_run0_eq

def box12133_0_gram131 : Tree 12 := .close 5 0xa194915454a1a951a941
private theorem box12133_0_gram131_checked : box12133_0_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram131_run (by decide +kernel)

def box12133_0_gram129 : Tree 12 := .split 52 0x54b851a4b58154b851a4b384b58154b851a4b58154b851a4814343b1b58154b851a45183b58154b85398b19851a4b58054b8b0318031b580b38493845183814343b19381b031b198b384814343b15398b198b384938143818031b18481434381b498918481434381 1 10 (85065168438236) box12133_0_gram130 box12133_0_gram131
private theorem box12133_0_gram129_checked : box12133_0_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram129_run box12133_0_gram129_left_eq box12133_0_gram129_right_eq box12133_0_gram130_checked box12133_0_gram131_checked

private def box12133_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram128_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381))).map Grid.toRows)
private def box12133_0_gram132_run0 : Option (Grid 12) := box12133_0_gram132_run0Rows.map Grid.ofRows
private theorem box12133_0_gram132_run0_eq : (box12133_0_gram128_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381)) = box12133_0_gram132_run0 := by decide +kernel

private theorem box12133_0_gram132_run : box12133_0_gram128_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381) = box12133_0_gram132_run0 :=
  box12133_0_gram132_run0_eq

private def box12133_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram132_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram132_left : Option (Grid 12) := box12133_0_gram132_leftRows.map Grid.ofRows
private theorem box12133_0_gram132_left_eq : splitChild? row12133Orientation.signs box12133_0_gram132_run0 0 0 1 10 (85065168438236) false = box12133_0_gram132_left := by decide +kernel

private def box12133_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram132_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram132_right : Option (Grid 12) := box12133_0_gram132_rightRows.map Grid.ofRows
private theorem box12133_0_gram132_right_eq : splitChild? row12133Orientation.signs box12133_0_gram132_run0 0 0 1 10 (85065168438236) true = box12133_0_gram132_right := by decide +kernel

private theorem box12133_0_gram133_run : box12133_0_gram132_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram132_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram132_left

private def box12133_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram132_left 0 0 1 8 (180948164742201) false).map Grid.toRows)
private def box12133_0_gram133_left : Option (Grid 12) := box12133_0_gram133_leftRows.map Grid.ofRows
private theorem box12133_0_gram133_left_eq : splitChild? row12133Orientation.signs box12133_0_gram132_left 0 0 1 8 (180948164742201) false = box12133_0_gram133_left := by decide +kernel

private def box12133_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram132_left 0 0 1 8 (180948164742201) true).map Grid.toRows)
private def box12133_0_gram133_right : Option (Grid 12) := box12133_0_gram133_rightRows.map Grid.ofRows
private theorem box12133_0_gram133_right_eq : splitChild? row12133Orientation.signs box12133_0_gram132_left 0 0 1 8 (180948164742201) true = box12133_0_gram133_right := by decide +kernel

private def box12133_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram133_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031))).map Grid.toRows)
private def box12133_0_gram134_run0 : Option (Grid 12) := box12133_0_gram134_run0Rows.map Grid.ofRows
private theorem box12133_0_gram134_run0_eq : (box12133_0_gram133_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031)) = box12133_0_gram134_run0 := by decide +kernel

private theorem box12133_0_gram134_run : box12133_0_gram133_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031) = box12133_0_gram134_run0 :=
  box12133_0_gram134_run0_eq

private def box12133_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram134_run0 0 0 4 8 (75525006868887) false).map Grid.toRows)
private def box12133_0_gram134_left : Option (Grid 12) := box12133_0_gram134_leftRows.map Grid.ofRows
private theorem box12133_0_gram134_left_eq : splitChild? row12133Orientation.signs box12133_0_gram134_run0 0 0 4 8 (75525006868887) false = box12133_0_gram134_left := by decide +kernel

private def box12133_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram134_run0 0 0 4 8 (75525006868887) true).map Grid.toRows)
private def box12133_0_gram134_right : Option (Grid 12) := box12133_0_gram134_rightRows.map Grid.ofRows
private theorem box12133_0_gram134_right_eq : splitChild? row12133Orientation.signs box12133_0_gram134_run0 0 0 4 8 (75525006868887) true = box12133_0_gram134_right := by decide +kernel

private def box12133_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram134_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b1845483518343b1b5a1ba41b580b4985398ba859384b184b084))).map Grid.toRows)
private def box12133_0_gram135_run0 : Option (Grid 12) := box12133_0_gram135_run0Rows.map Grid.ofRows
private theorem box12133_0_gram135_run0_eq : (box12133_0_gram134_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b1845483518343b1b5a1ba41b580b4985398ba859384b184b084)) = box12133_0_gram135_run0 := by decide +kernel

private theorem box12133_0_gram135_run : box12133_0_gram134_left.bind (run row12133Orientation.signs 16 0xb1a5ba8551a4b1845483518343b1b5a1ba41b580b4985398ba859384b184b084) = box12133_0_gram135_run0 :=
  box12133_0_gram135_run0_eq

def box12133_0_gram135 : Tree 12 := .close 16 0xb1a5ba8551a4b1845483518343b1b5a1ba41b580b4985398ba859384b184b084
private theorem box12133_0_gram135_checked : box12133_0_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram134_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram135_run (by decide +kernel)

private def box12133_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram134_right.bind (run row12133Orientation.signs 9 0xba85a8b4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_0_gram136_run0 : Option (Grid 12) := box12133_0_gram136_run0Rows.map Grid.ofRows
private theorem box12133_0_gram136_run0_eq : (box12133_0_gram134_right.bind (run row12133Orientation.signs 9 0xba85a8b4b5a1ba41b498b198ba859184a841)) = box12133_0_gram136_run0 := by decide +kernel

private theorem box12133_0_gram136_run : box12133_0_gram134_right.bind (run row12133Orientation.signs 9 0xba85a8b4b5a1ba41b498b198ba859184a841) = box12133_0_gram136_run0 :=
  box12133_0_gram136_run0_eq

def box12133_0_gram136 : Tree 12 := .close 9 0xba85a8b4b5a1ba41b498b198ba859184a841
private theorem box12133_0_gram136_checked : box12133_0_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram134_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram136_run (by decide +kernel)

def box12133_0_gram134 : Tree 12 := .split 9 0xb580b08451835398ba8493844381a8418031 4 8 (75525006868887) box12133_0_gram135 box12133_0_gram136
private theorem box12133_0_gram134_checked : box12133_0_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram133_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram134_run box12133_0_gram134_left_eq box12133_0_gram134_right_eq box12133_0_gram135_checked box12133_0_gram136_checked

private def box12133_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram133_right.bind (run row12133Orientation.signs 31 0xa95495a154a1a95154b8519891a451a4b5a1a95154b8ba8551a4ba41b58054b8ba94b04343b1a9414031b580b1985198b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_0_gram137_run0 : Option (Grid 12) := box12133_0_gram137_run0Rows.map Grid.ofRows
private theorem box12133_0_gram137_run0_eq : (box12133_0_gram133_right.bind (run row12133Orientation.signs 31 0xa95495a154a1a95154b8519891a451a4b5a1a95154b8ba8551a4ba41b58054b8ba94b04343b1a9414031b580b1985198b3849184b08440834381a8418031)) = box12133_0_gram137_run0 := by decide +kernel

private theorem box12133_0_gram137_run : box12133_0_gram133_right.bind (run row12133Orientation.signs 31 0xa95495a154a1a95154b8519891a451a4b5a1a95154b8ba8551a4ba41b58054b8ba94b04343b1a9414031b580b1985198b3849184b08440834381a8418031) = box12133_0_gram137_run0 :=
  box12133_0_gram137_run0_eq

def box12133_0_gram137 : Tree 12 := .close 31 0xa95495a154a1a95154b8519891a451a4b5a1a95154b8ba8551a4ba41b58054b8ba94b04343b1a9414031b580b1985198b3849184b08440834381a8418031
private theorem box12133_0_gram137_checked : box12133_0_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram133_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram137_run (by decide +kernel)

def box12133_0_gram133 : Tree 12 := .split 0 0x0 1 8 (180948164742201) box12133_0_gram134 box12133_0_gram137
private theorem box12133_0_gram133_checked : box12133_0_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram132_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram133_run box12133_0_gram133_left_eq box12133_0_gram133_right_eq box12133_0_gram134_checked box12133_0_gram137_checked

private def box12133_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram132_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_0_gram138_run0 : Option (Grid 12) := box12133_0_gram138_run0Rows.map Grid.ofRows
private theorem box12133_0_gram138_run0_eq : (box12133_0_gram132_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_0_gram138_run0 := by decide +kernel

private theorem box12133_0_gram138_run : box12133_0_gram132_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_0_gram138_run0 :=
  box12133_0_gram138_run0_eq

private def box12133_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram138_run0 0 0 1 8 (180948164742201) false).map Grid.toRows)
private def box12133_0_gram138_left : Option (Grid 12) := box12133_0_gram138_leftRows.map Grid.ofRows
private theorem box12133_0_gram138_left_eq : splitChild? row12133Orientation.signs box12133_0_gram138_run0 0 0 1 8 (180948164742201) false = box12133_0_gram138_left := by decide +kernel

private def box12133_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram138_run0 0 0 1 8 (180948164742201) true).map Grid.toRows)
private def box12133_0_gram138_right : Option (Grid 12) := box12133_0_gram138_rightRows.map Grid.ofRows
private theorem box12133_0_gram138_right_eq : splitChild? row12133Orientation.signs box12133_0_gram138_run0 0 0 1 8 (180948164742201) true = box12133_0_gram138_right := by decide +kernel

private def box12133_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram138_left.bind (run row12133Orientation.signs 27 0x51a451949154548353b1b5a154a151baba8551a45183a8b1ba4154b8b1a4b580ba85b0844031b5805398b1989384b0844381a8418031))).map Grid.toRows)
private def box12133_0_gram139_run0 : Option (Grid 12) := box12133_0_gram139_run0Rows.map Grid.ofRows
private theorem box12133_0_gram139_run0_eq : (box12133_0_gram138_left.bind (run row12133Orientation.signs 27 0x51a451949154548353b1b5a154a151baba8551a45183a8b1ba4154b8b1a4b580ba85b0844031b5805398b1989384b0844381a8418031)) = box12133_0_gram139_run0 := by decide +kernel

private theorem box12133_0_gram139_run : box12133_0_gram138_left.bind (run row12133Orientation.signs 27 0x51a451949154548353b1b5a154a151baba8551a45183a8b1ba4154b8b1a4b580ba85b0844031b5805398b1989384b0844381a8418031) = box12133_0_gram139_run0 :=
  box12133_0_gram139_run0_eq

def box12133_0_gram139 : Tree 12 := .close 27 0x51a451949154548353b1b5a154a151baba8551a45183a8b1ba4154b8b1a4b580ba85b0844031b5805398b1989384b0844381a8418031
private theorem box12133_0_gram139_checked : box12133_0_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram139_run (by decide +kernel)

private def box12133_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram138_right.bind (run row12133Orientation.signs 23 0xb1a5ba85a8b4a1b4b1a451a4b58054b8ba85b04343b1ba414031b580b1985198b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_0_gram140_run0 : Option (Grid 12) := box12133_0_gram140_run0Rows.map Grid.ofRows
private theorem box12133_0_gram140_run0_eq : (box12133_0_gram138_right.bind (run row12133Orientation.signs 23 0xb1a5ba85a8b4a1b4b1a451a4b58054b8ba85b04343b1ba414031b580b1985198b3849184b08440834381a8418031)) = box12133_0_gram140_run0 := by decide +kernel

private theorem box12133_0_gram140_run : box12133_0_gram138_right.bind (run row12133Orientation.signs 23 0xb1a5ba85a8b4a1b4b1a451a4b58054b8ba85b04343b1ba414031b580b1985198b3849184b08440834381a8418031) = box12133_0_gram140_run0 :=
  box12133_0_gram140_run0_eq

def box12133_0_gram140 : Tree 12 := .close 23 0xb1a5ba85a8b4a1b4b1a451a4b58054b8ba85b04343b1ba414031b580b1985198b3849184b08440834381a8418031
private theorem box12133_0_gram140_checked : box12133_0_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram140_run (by decide +kernel)

def box12133_0_gram138 : Tree 12 := .split 2 0xba94a941 1 8 (180948164742201) box12133_0_gram139 box12133_0_gram140
private theorem box12133_0_gram138_checked : box12133_0_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram138_run box12133_0_gram138_left_eq box12133_0_gram138_right_eq box12133_0_gram139_checked box12133_0_gram140_checked

def box12133_0_gram132 : Tree 12 := .split 7 0x403143b1b384b498b19891844381 1 10 (85065168438236) box12133_0_gram133 box12133_0_gram138
private theorem box12133_0_gram132_checked : box12133_0_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram128_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram132_run box12133_0_gram132_left_eq box12133_0_gram132_right_eq box12133_0_gram133_checked box12133_0_gram138_checked

def box12133_0_gram128 : Tree 12 := .split 1 0x8431 4 8 (58192222200754) box12133_0_gram129 box12133_0_gram132
private theorem box12133_0_gram128_checked : box12133_0_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram128_run box12133_0_gram128_left_eq box12133_0_gram128_right_eq box12133_0_gram129_checked box12133_0_gram132_checked

def box12133_0_gram104 : Tree 12 := .split 0 0x0 1 8 (157739010438956) box12133_0_gram105 box12133_0_gram128
theorem box12133_0_gram104_checked : box12133_0_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram56_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram104_run box12133_0_gram104_left_eq box12133_0_gram104_right_eq box12133_0_gram105_checked box12133_0_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
