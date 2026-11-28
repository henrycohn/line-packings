module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_6_gram146_run : box12133_6_gram70_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram70_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram70_right

private def box12133_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram70_right 0 0 1 8 (160910657686000) false).map Grid.toRows)
private def box12133_6_gram146_left : Option (Grid 12) := box12133_6_gram146_leftRows.map Grid.ofRows
private theorem box12133_6_gram146_left_eq : splitChild? row12133Orientation.signs box12133_6_gram70_right 0 0 1 8 (160910657686000) false = box12133_6_gram146_left := by decide +kernel

private def box12133_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram70_right 0 0 1 8 (160910657686000) true).map Grid.toRows)
private def box12133_6_gram146_right : Option (Grid 12) := box12133_6_gram146_rightRows.map Grid.ofRows
private theorem box12133_6_gram146_right_eq : splitChild? row12133Orientation.signs box12133_6_gram70_right 0 0 1 8 (160910657686000) true = box12133_6_gram146_right := by decide +kernel

private theorem box12133_6_gram147_run : box12133_6_gram146_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram146_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram146_left

private def box12133_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram146_left 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram147_left : Option (Grid 12) := box12133_6_gram147_leftRows.map Grid.ofRows
private theorem box12133_6_gram147_left_eq : splitChild? row12133Orientation.signs box12133_6_gram146_left 0 0 4 8 (58814140639893) false = box12133_6_gram147_left := by decide +kernel

private def box12133_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram146_left 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram147_right : Option (Grid 12) := box12133_6_gram147_rightRows.map Grid.ofRows
private theorem box12133_6_gram147_right_eq : splitChild? row12133Orientation.signs box12133_6_gram146_left 0 0 4 8 (58814140639893) true = box12133_6_gram147_right := by decide +kernel

private def box12133_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram147_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_6_gram148_run0 : Option (Grid 12) := box12133_6_gram148_run0Rows.map Grid.ofRows
private theorem box12133_6_gram148_run0_eq : (box12133_6_gram147_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_6_gram148_run0 := by decide +kernel

private theorem box12133_6_gram148_run : box12133_6_gram147_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_6_gram148_run0 :=
  box12133_6_gram148_run0_eq

private def box12133_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram148_left : Option (Grid 12) := box12133_6_gram148_leftRows.map Grid.ofRows
private theorem box12133_6_gram148_left_eq : splitChild? row12133Orientation.signs box12133_6_gram148_run0 0 0 1 10 (89930292986377) false = box12133_6_gram148_left := by decide +kernel

private def box12133_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram148_right : Option (Grid 12) := box12133_6_gram148_rightRows.map Grid.ofRows
private theorem box12133_6_gram148_right_eq : splitChild? row12133Orientation.signs box12133_6_gram148_run0 0 0 1 10 (89930292986377) true = box12133_6_gram148_right := by decide +kernel

private theorem box12133_6_gram149_run : box12133_6_gram148_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram148_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram148_left

private def box12133_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_left 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram149_left : Option (Grid 12) := box12133_6_gram149_leftRows.map Grid.ofRows
private theorem box12133_6_gram149_left_eq : splitChild? row12133Orientation.signs box12133_6_gram148_left 0 0 1 8 (138179019285479) false = box12133_6_gram149_left := by decide +kernel

private def box12133_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_left 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram149_right : Option (Grid 12) := box12133_6_gram149_rightRows.map Grid.ofRows
private theorem box12133_6_gram149_right_eq : splitChild? row12133Orientation.signs box12133_6_gram148_left 0 0 1 8 (138179019285479) true = box12133_6_gram149_right := by decide +kernel

private def box12133_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram149_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_6_gram150_run0 : Option (Grid 12) := box12133_6_gram150_run0Rows.map Grid.ofRows
private theorem box12133_6_gram150_run0_eq : (box12133_6_gram149_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031)) = box12133_6_gram150_run0 := by decide +kernel

private theorem box12133_6_gram150_run : box12133_6_gram149_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031) = box12133_6_gram150_run0 :=
  box12133_6_gram150_run0_eq

private def box12133_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram150_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram150_left : Option (Grid 12) := box12133_6_gram150_leftRows.map Grid.ofRows
private theorem box12133_6_gram150_left_eq : splitChild? row12133Orientation.signs box12133_6_gram150_run0 0 0 4 8 (39439124362935) false = box12133_6_gram150_left := by decide +kernel

private def box12133_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram150_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram150_right : Option (Grid 12) := box12133_6_gram150_rightRows.map Grid.ofRows
private theorem box12133_6_gram150_right_eq : splitChild? row12133Orientation.signs box12133_6_gram150_run0 0 0 4 8 (39439124362935) true = box12133_6_gram150_right := by decide +kernel

private def box12133_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram150_left.bind (run row12133Orientation.signs 15 0x51a951a454b8ba85a941b58051b8b498b198b0989184908443814081a841))).map Grid.toRows)
private def box12133_6_gram151_run0 : Option (Grid 12) := box12133_6_gram151_run0Rows.map Grid.ofRows
private theorem box12133_6_gram151_run0_eq : (box12133_6_gram150_left.bind (run row12133Orientation.signs 15 0x51a951a454b8ba85a941b58051b8b498b198b0989184908443814081a841)) = box12133_6_gram151_run0 := by decide +kernel

private theorem box12133_6_gram151_run : box12133_6_gram150_left.bind (run row12133Orientation.signs 15 0x51a951a454b8ba85a941b58051b8b498b198b0989184908443814081a841) = box12133_6_gram151_run0 :=
  box12133_6_gram151_run0_eq

private def box12133_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram151_run0 0 0 1 10 (78285928836310) false).map Grid.toRows)
private def box12133_6_gram151_left : Option (Grid 12) := box12133_6_gram151_leftRows.map Grid.ofRows
private theorem box12133_6_gram151_left_eq : splitChild? row12133Orientation.signs box12133_6_gram151_run0 0 0 1 10 (78285928836310) false = box12133_6_gram151_left := by decide +kernel

private def box12133_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram151_run0 0 0 1 10 (78285928836310) true).map Grid.toRows)
private def box12133_6_gram151_right : Option (Grid 12) := box12133_6_gram151_rightRows.map Grid.ofRows
private theorem box12133_6_gram151_right_eq : splitChild? row12133Orientation.signs box12133_6_gram151_run0 0 0 1 10 (78285928836310) true = box12133_6_gram151_right := by decide +kernel

private def box12133_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram151_left.bind (run row12133Orientation.signs 21 0xba853240421042a554b8b5a1ba85b5a1ba85b5a1ba85b5a1ba85b5a151a9ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_6_gram152_run0 : Option (Grid 12) := box12133_6_gram152_run0Rows.map Grid.ofRows
private theorem box12133_6_gram152_run0_eq : (box12133_6_gram151_left.bind (run row12133Orientation.signs 21 0xba853240421042a554b8b5a1ba85b5a1ba85b5a1ba85b5a1ba85b5a151a9ba85b5a1ba81a941a841a041)) = box12133_6_gram152_run0 := by decide +kernel

private theorem box12133_6_gram152_run : box12133_6_gram151_left.bind (run row12133Orientation.signs 21 0xba853240421042a554b8b5a1ba85b5a1ba85b5a1ba85b5a1ba85b5a151a9ba85b5a1ba81a941a841a041) = box12133_6_gram152_run0 :=
  box12133_6_gram152_run0_eq

private def box12133_6_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram152_run0 0 0 1 8 (126813200085218) false).map Grid.toRows)
private def box12133_6_gram152_left : Option (Grid 12) := box12133_6_gram152_leftRows.map Grid.ofRows
private theorem box12133_6_gram152_left_eq : splitChild? row12133Orientation.signs box12133_6_gram152_run0 0 0 1 8 (126813200085218) false = box12133_6_gram152_left := by decide +kernel

private def box12133_6_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram152_run0 0 0 1 8 (126813200085218) true).map Grid.toRows)
private def box12133_6_gram152_right : Option (Grid 12) := box12133_6_gram152_rightRows.map Grid.ofRows
private theorem box12133_6_gram152_right_eq : splitChild? row12133Orientation.signs box12133_6_gram152_run0 0 0 1 8 (126813200085218) true = box12133_6_gram152_right := by decide +kernel

private def box12133_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram152_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a1ba81a25150a951b8b198b098a0819081a84180312130))).map Grid.toRows)
private def box12133_6_gram153_run0 : Option (Grid 12) := box12133_6_gram153_run0Rows.map Grid.ofRows
private theorem box12133_6_gram153_run0_eq : (box12133_6_gram152_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a1ba81a25150a951b8b198b098a0819081a84180312130)) = box12133_6_gram153_run0 := by decide +kernel

private theorem box12133_6_gram153_run : box12133_6_gram152_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a1ba81a25150a951b8b198b098a0819081a84180312130) = box12133_6_gram153_run0 :=
  box12133_6_gram153_run0_eq

def box12133_6_gram153 : Tree 12 := .close 14 0xb052b5a1b2a1ba81a25150a951b8b198b098a0819081a84180312130
private theorem box12133_6_gram153_checked : box12133_6_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram152_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram153_run (by decide +kernel)

private def box12133_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram152_right.bind (run row12133Orientation.signs 13 0x81b0b180b198b052b5a1b2a150a1ba81a081a251a84180312130))).map Grid.toRows)
private def box12133_6_gram154_run0 : Option (Grid 12) := box12133_6_gram154_run0Rows.map Grid.ofRows
private theorem box12133_6_gram154_run0_eq : (box12133_6_gram152_right.bind (run row12133Orientation.signs 13 0x81b0b180b198b052b5a1b2a150a1ba81a081a251a84180312130)) = box12133_6_gram154_run0 := by decide +kernel

private theorem box12133_6_gram154_run : box12133_6_gram152_right.bind (run row12133Orientation.signs 13 0x81b0b180b198b052b5a1b2a150a1ba81a081a251a84180312130) = box12133_6_gram154_run0 :=
  box12133_6_gram154_run0_eq

def box12133_6_gram154 : Tree 12 := .close 13 0x81b0b180b198b052b5a1b2a150a1ba81a081a251a84180312130
private theorem box12133_6_gram154_checked : box12133_6_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram152_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram154_run (by decide +kernel)

def box12133_6_gram152 : Tree 12 := .split 21 0xba853240421042a554b8b5a1ba85b5a1ba85b5a1ba85b5a1ba85b5a151a9ba85b5a1ba81a941a841a041 1 8 (126813200085218) box12133_6_gram153 box12133_6_gram154
private theorem box12133_6_gram152_checked : box12133_6_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram152_run box12133_6_gram152_left_eq box12133_6_gram152_right_eq box12133_6_gram153_checked box12133_6_gram154_checked

private def box12133_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram151_right.bind (run row12133Orientation.signs 32 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142513240213090b842a551a4b052b5a1b2a1324050a954b842a5a095ba85b5a154a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041))).map Grid.toRows)
private def box12133_6_gram155_run0 : Option (Grid 12) := box12133_6_gram155_run0Rows.map Grid.ofRows
private theorem box12133_6_gram155_run0_eq : (box12133_6_gram151_right.bind (run row12133Orientation.signs 32 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142513240213090b842a551a4b052b5a1b2a1324050a954b842a5a095ba85b5a154a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041)) = box12133_6_gram155_run0 := by decide +kernel

private def box12133_6_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram155_run0.bind (run row12133Orientation.signs 14 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052))).map Grid.toRows)
private def box12133_6_gram155_run32 : Option (Grid 12) := box12133_6_gram155_run32Rows.map Grid.ofRows
private theorem box12133_6_gram155_run32_eq : (box12133_6_gram155_run0.bind (run row12133Orientation.signs 14 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052)) = box12133_6_gram155_run32 := by decide +kernel

private theorem box12133_6_gram155_run : box12133_6_gram151_right.bind (run row12133Orientation.signs 46 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142513240213090b842a551a4b052b5a1b2a1324050a954b842a5a095ba85b5a154a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041) = box12133_6_gram155_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142513240213090b842a551a4b052b5a1b2a1324050a954b842a5a095ba85b5a154a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041 box12133_6_gram155_run0_eq (box12133_6_gram155_run32_eq)

def box12133_6_gram155 : Tree 12 := .close 46 0xb13232b1b231b321b1802130b120321021bab098ba85a2858243b052b5a1b2a1a25142513240213090b842a551a4b052b5a1b2a1324050a954b842a5a095ba85b5a154a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041
private theorem box12133_6_gram155_checked : box12133_6_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram155_run (by decide +kernel)

def box12133_6_gram151 : Tree 12 := .split 15 0x51a951a454b8ba85a941b58051b8b498b198b0989184908443814081a841 1 10 (78285928836310) box12133_6_gram152 box12133_6_gram155
private theorem box12133_6_gram151_checked : box12133_6_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram150_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram151_run box12133_6_gram151_left_eq box12133_6_gram151_right_eq box12133_6_gram152_checked box12133_6_gram155_checked

private def box12133_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram150_right.bind (run row12133Orientation.signs 28 0xb08440b3b062b2a1a251ba8551a460b3ba41b580a84054b8b384b184b0845183a041b580b4985398b09893849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_6_gram156_run0 : Option (Grid 12) := box12133_6_gram156_run0Rows.map Grid.ofRows
private theorem box12133_6_gram156_run0_eq : (box12133_6_gram150_right.bind (run row12133Orientation.signs 28 0xb08440b3b062b2a1a251ba8551a460b3ba41b580a84054b8b384b184b0845183a041b580b4985398b09893849084ba814381a0814081a841)) = box12133_6_gram156_run0 := by decide +kernel

private theorem box12133_6_gram156_run : box12133_6_gram150_right.bind (run row12133Orientation.signs 28 0xb08440b3b062b2a1a251ba8551a460b3ba41b580a84054b8b384b184b0845183a041b580b4985398b09893849084ba814381a0814081a841) = box12133_6_gram156_run0 :=
  box12133_6_gram156_run0_eq

def box12133_6_gram156 : Tree 12 := .close 28 0xb08440b3b062b2a1a251ba8551a460b3ba41b580a84054b8b384b184b0845183a041b580b4985398b09893849084ba814381a0814081a841
private theorem box12133_6_gram156_checked : box12133_6_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram150_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram156_run (by decide +kernel)

def box12133_6_gram150 : Tree 12 := .split 8 0x509890819031b1989384938143818031 4 8 (39439124362935) box12133_6_gram151 box12133_6_gram156
private theorem box12133_6_gram150_checked : box12133_6_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram149_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram150_run box12133_6_gram150_left_eq box12133_6_gram150_right_eq box12133_6_gram151_checked box12133_6_gram156_checked

private def box12133_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram149_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918493818031))).map Grid.toRows)
private def box12133_6_gram157_run0 : Option (Grid 12) := box12133_6_gram157_run0Rows.map Grid.ofRows
private theorem box12133_6_gram157_run0_eq : (box12133_6_gram149_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918493818031)) = box12133_6_gram157_run0 := by decide +kernel

private theorem box12133_6_gram157_run : box12133_6_gram149_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918493818031) = box12133_6_gram157_run0 :=
  box12133_6_gram157_run0_eq

private def box12133_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram157_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram157_left : Option (Grid 12) := box12133_6_gram157_leftRows.map Grid.ofRows
private theorem box12133_6_gram157_left_eq : splitChild? row12133Orientation.signs box12133_6_gram157_run0 0 0 4 8 (39439124362935) false = box12133_6_gram157_left := by decide +kernel

private def box12133_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram157_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram157_right : Option (Grid 12) := box12133_6_gram157_rightRows.map Grid.ofRows
private theorem box12133_6_gram157_right_eq : splitChild? row12133Orientation.signs box12133_6_gram157_run0 0 0 4 8 (39439124362935) true = box12133_6_gram157_right := by decide +kernel

private def box12133_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram157_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1b581ba51a25151a950a95098ba8551a45183ba419031b58050a954b85398b4819381a941a0414031b580b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_6_gram158_run0 : Option (Grid 12) := box12133_6_gram158_run0Rows.map Grid.ofRows
private theorem box12133_6_gram158_run0_eq : (box12133_6_gram157_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b2a1b581ba51a25151a950a95098ba8551a45183ba419031b58050a954b85398b4819381a941a0414031b580b198b098938491849084ba8143814081a841)) = box12133_6_gram158_run0 := by decide +kernel

private def box12133_6_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram158_run0.bind (run row12133Orientation.signs 2 0x80b990b8))).map Grid.toRows)
private def box12133_6_gram158_run32 : Option (Grid 12) := box12133_6_gram158_run32Rows.map Grid.ofRows
private theorem box12133_6_gram158_run32_eq : (box12133_6_gram158_run0.bind (run row12133Orientation.signs 2 0x80b990b8)) = box12133_6_gram158_run32 := by decide +kernel

private theorem box12133_6_gram158_run : box12133_6_gram157_left.bind (run row12133Orientation.signs 34 0x80b990b8b052b2a1b581ba51a25151a950a95098ba8551a45183ba419031b58050a954b85398b4819381a941a0414031b580b198b098938491849084ba8143814081a841) = box12133_6_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x80b990b8b052b2a1b581ba51a25151a950a95098ba8551a45183ba419031b58050a954b85398b4819381a941a0414031b580b198b098938491849084ba8143814081a841 box12133_6_gram158_run0_eq (box12133_6_gram158_run32_eq)

def box12133_6_gram158 : Tree 12 := .close 34 0x80b990b8b052b2a1b581ba51a25151a950a95098ba8551a45183ba419031b58050a954b85398b4819381a941a0414031b580b198b098938491849084ba8143814081a841
private theorem box12133_6_gram158_checked : box12133_6_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram157_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram158_run (by decide +kernel)

private def box12133_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram157_right.bind (run row12133Orientation.signs 31 0x21a4a2b342b3a3b1a25142512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_6_gram159_run0 : Option (Grid 12) := box12133_6_gram159_run0Rows.map Grid.ofRows
private theorem box12133_6_gram159_run0_eq : (box12133_6_gram157_right.bind (run row12133Orientation.signs 31 0x21a4a2b342b3a3b1a25142512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841)) = box12133_6_gram159_run0 := by decide +kernel

private theorem box12133_6_gram159_run : box12133_6_gram157_right.bind (run row12133Orientation.signs 31 0x21a4a2b342b3a3b1a25142512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841) = box12133_6_gram159_run0 :=
  box12133_6_gram159_run0_eq

def box12133_6_gram159 : Tree 12 := .close 31 0x21a4a2b342b3a3b1a25142512130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_6_gram159_checked : box12133_6_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram157_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram159_run (by decide +kernel)

def box12133_6_gram157 : Tree 12 := .split 9 0xb580b09890819031b1989384918493818031 4 8 (39439124362935) box12133_6_gram158 box12133_6_gram159
private theorem box12133_6_gram157_checked : box12133_6_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram149_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram157_run box12133_6_gram157_left_eq box12133_6_gram157_right_eq box12133_6_gram158_checked box12133_6_gram159_checked

def box12133_6_gram149 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram150 box12133_6_gram157
private theorem box12133_6_gram149_checked : box12133_6_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram148_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram149_run box12133_6_gram149_left_eq box12133_6_gram149_right_eq box12133_6_gram150_checked box12133_6_gram157_checked

private theorem box12133_6_gram160_run : box12133_6_gram148_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram148_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram148_right

private def box12133_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_right 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram160_left : Option (Grid 12) := box12133_6_gram160_leftRows.map Grid.ofRows
private theorem box12133_6_gram160_left_eq : splitChild? row12133Orientation.signs box12133_6_gram148_right 0 0 1 8 (138179019285479) false = box12133_6_gram160_left := by decide +kernel

private def box12133_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram148_right 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram160_right : Option (Grid 12) := box12133_6_gram160_rightRows.map Grid.ofRows
private theorem box12133_6_gram160_right_eq : splitChild? row12133Orientation.signs box12133_6_gram148_right 0 0 1 8 (138179019285479) true = box12133_6_gram160_right := by decide +kernel

private def box12133_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram160_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_6_gram161_run0 : Option (Grid 12) := box12133_6_gram161_run0Rows.map Grid.ofRows
private theorem box12133_6_gram161_run0_eq : (box12133_6_gram160_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_6_gram161_run0 := by decide +kernel

private theorem box12133_6_gram161_run : box12133_6_gram160_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_6_gram161_run0 :=
  box12133_6_gram161_run0_eq

private def box12133_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram161_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram161_left : Option (Grid 12) := box12133_6_gram161_leftRows.map Grid.ofRows
private theorem box12133_6_gram161_left_eq : splitChild? row12133Orientation.signs box12133_6_gram161_run0 0 0 4 8 (39439124362935) false = box12133_6_gram161_left := by decide +kernel

private def box12133_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram161_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram161_right : Option (Grid 12) := box12133_6_gram161_rightRows.map Grid.ofRows
private theorem box12133_6_gram161_right_eq : splitChild? row12133Orientation.signs box12133_6_gram161_run0 0 0 4 8 (39439124362935) true = box12133_6_gram161_right := by decide +kernel

private def box12133_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram161_left.bind (run row12133Orientation.signs 27 0x80b990b8b052b2a1ba81b58190815081a251803181a5ba8551a454b8b58151a454b8b58151a951a4a94154b851b8b498b1989184a841))).map Grid.toRows)
private def box12133_6_gram162_run0 : Option (Grid 12) := box12133_6_gram162_run0Rows.map Grid.ofRows
private theorem box12133_6_gram162_run0_eq : (box12133_6_gram161_left.bind (run row12133Orientation.signs 27 0x80b990b8b052b2a1ba81b58190815081a251803181a5ba8551a454b8b58151a454b8b58151a951a4a94154b851b8b498b1989184a841)) = box12133_6_gram162_run0 := by decide +kernel

private theorem box12133_6_gram162_run : box12133_6_gram161_left.bind (run row12133Orientation.signs 27 0x80b990b8b052b2a1ba81b58190815081a251803181a5ba8551a454b8b58151a454b8b58151a951a4a94154b851b8b498b1989184a841) = box12133_6_gram162_run0 :=
  box12133_6_gram162_run0_eq

def box12133_6_gram162 : Tree 12 := .close 27 0x80b990b8b052b2a1ba81b58190815081a251803181a5ba8551a454b8b58151a454b8b58151a951a4a94154b851b8b498b1989184a841
private theorem box12133_6_gram162_checked : box12133_6_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram161_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram162_run (by decide +kernel)

private def box12133_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram161_right.bind (run row12133Orientation.signs 28 0x32b12130321021baba85b5a1b2a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba814381a0814081a841))).map Grid.toRows)
private def box12133_6_gram163_run0 : Option (Grid 12) := box12133_6_gram163_run0Rows.map Grid.ofRows
private theorem box12133_6_gram163_run0_eq : (box12133_6_gram161_right.bind (run row12133Orientation.signs 28 0x32b12130321021baba85b5a1b2a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba814381a0814081a841)) = box12133_6_gram163_run0 := by decide +kernel

private theorem box12133_6_gram163_run : box12133_6_gram161_right.bind (run row12133Orientation.signs 28 0x32b12130321021baba85b5a1b2a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba814381a0814081a841) = box12133_6_gram163_run0 :=
  box12133_6_gram163_run0_eq

def box12133_6_gram163 : Tree 12 := .close 28 0x32b12130321021baba85b5a1b2a1a251ba41a84051a9ba8551a4b384b1845183a941a04154b8b498539893849184ba814381a0814081a841
private theorem box12133_6_gram163_checked : box12133_6_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram163_run (by decide +kernel)

def box12133_6_gram161 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (39439124362935) box12133_6_gram162 box12133_6_gram163
private theorem box12133_6_gram161_checked : box12133_6_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram161_run box12133_6_gram161_left_eq box12133_6_gram161_right_eq box12133_6_gram162_checked box12133_6_gram163_checked

private def box12133_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram160_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_6_gram164_run0 : Option (Grid 12) := box12133_6_gram164_run0Rows.map Grid.ofRows
private theorem box12133_6_gram164_run0_eq : (box12133_6_gram160_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_6_gram164_run0 := by decide +kernel

private theorem box12133_6_gram164_run : box12133_6_gram160_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_6_gram164_run0 :=
  box12133_6_gram164_run0_eq

private def box12133_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram164_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram164_left : Option (Grid 12) := box12133_6_gram164_leftRows.map Grid.ofRows
private theorem box12133_6_gram164_left_eq : splitChild? row12133Orientation.signs box12133_6_gram164_run0 0 0 4 8 (39439124362935) false = box12133_6_gram164_left := by decide +kernel

private def box12133_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram164_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram164_right : Option (Grid 12) := box12133_6_gram164_rightRows.map Grid.ofRows
private theorem box12133_6_gram164_right_eq : splitChild? row12133Orientation.signs box12133_6_gram164_run0 0 0 4 8 (39439124362935) true = box12133_6_gram164_right := by decide +kernel

private def box12133_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram164_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_6_gram165_run0 : Option (Grid 12) := box12133_6_gram165_run0Rows.map Grid.ofRows
private theorem box12133_6_gram165_run0_eq : (box12133_6_gram164_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_6_gram165_run0 := by decide +kernel

private theorem box12133_6_gram165_run : box12133_6_gram164_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_6_gram165_run0 :=
  box12133_6_gram165_run0_eq

def box12133_6_gram165 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_6_gram165_checked : box12133_6_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram164_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram165_run (by decide +kernel)

private def box12133_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram164_right.bind (run row12133Orientation.signs 22 0xb3a55394b5845384a3b1b5a154a15381ba41ba85a38551a4b384b184518354b8b49853989384ba814381a841))).map Grid.toRows)
private def box12133_6_gram166_run0 : Option (Grid 12) := box12133_6_gram166_run0Rows.map Grid.ofRows
private theorem box12133_6_gram166_run0_eq : (box12133_6_gram164_right.bind (run row12133Orientation.signs 22 0xb3a55394b5845384a3b1b5a154a15381ba41ba85a38551a4b384b184518354b8b49853989384ba814381a841)) = box12133_6_gram166_run0 := by decide +kernel

private theorem box12133_6_gram166_run : box12133_6_gram164_right.bind (run row12133Orientation.signs 22 0xb3a55394b5845384a3b1b5a154a15381ba41ba85a38551a4b384b184518354b8b49853989384ba814381a841) = box12133_6_gram166_run0 :=
  box12133_6_gram166_run0_eq

def box12133_6_gram166 : Tree 12 := .close 22 0xb3a55394b5845384a3b1b5a154a15381ba41ba85a38551a4b384b184518354b8b49853989384ba814381a841
private theorem box12133_6_gram166_checked : box12133_6_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram166_run (by decide +kernel)

def box12133_6_gram164 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (39439124362935) box12133_6_gram165 box12133_6_gram166
private theorem box12133_6_gram164_checked : box12133_6_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram164_run box12133_6_gram164_left_eq box12133_6_gram164_right_eq box12133_6_gram165_checked box12133_6_gram166_checked

def box12133_6_gram160 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram161 box12133_6_gram164
private theorem box12133_6_gram160_checked : box12133_6_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram148_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram160_run box12133_6_gram160_left_eq box12133_6_gram160_right_eq box12133_6_gram161_checked box12133_6_gram164_checked

def box12133_6_gram148 : Tree 12 := .split 1 0x9184 1 10 (89930292986377) box12133_6_gram149 box12133_6_gram160
private theorem box12133_6_gram148_checked : box12133_6_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram147_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram148_run box12133_6_gram148_left_eq box12133_6_gram148_right_eq box12133_6_gram149_checked box12133_6_gram160_checked

private def box12133_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram147_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_6_gram167_run0 : Option (Grid 12) := box12133_6_gram167_run0Rows.map Grid.ofRows
private theorem box12133_6_gram167_run0_eq : (box12133_6_gram147_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_6_gram167_run0 := by decide +kernel

private theorem box12133_6_gram167_run : box12133_6_gram147_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_6_gram167_run0 :=
  box12133_6_gram167_run0_eq

private def box12133_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram167_left : Option (Grid 12) := box12133_6_gram167_leftRows.map Grid.ofRows
private theorem box12133_6_gram167_left_eq : splitChild? row12133Orientation.signs box12133_6_gram167_run0 0 0 1 10 (89930292986377) false = box12133_6_gram167_left := by decide +kernel

private def box12133_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram167_right : Option (Grid 12) := box12133_6_gram167_rightRows.map Grid.ofRows
private theorem box12133_6_gram167_right_eq : splitChild? row12133Orientation.signs box12133_6_gram167_run0 0 0 1 10 (89930292986377) true = box12133_6_gram167_right := by decide +kernel

private theorem box12133_6_gram168_run : box12133_6_gram167_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram167_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram167_left

private def box12133_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_left 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram168_left : Option (Grid 12) := box12133_6_gram168_leftRows.map Grid.ofRows
private theorem box12133_6_gram168_left_eq : splitChild? row12133Orientation.signs box12133_6_gram167_left 0 0 1 8 (138179019285479) false = box12133_6_gram168_left := by decide +kernel

private def box12133_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_left 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram168_right : Option (Grid 12) := box12133_6_gram168_rightRows.map Grid.ofRows
private theorem box12133_6_gram168_right_eq : splitChild? row12133Orientation.signs box12133_6_gram167_left 0 0 1 8 (138179019285479) true = box12133_6_gram168_right := by decide +kernel

private def box12133_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram168_left.bind (run row12133Orientation.signs 14 0x5183a0419031b58042105398ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_6_gram169_run0 : Option (Grid 12) := box12133_6_gram169_run0Rows.map Grid.ofRows
private theorem box12133_6_gram169_run0_eq : (box12133_6_gram168_left.bind (run row12133Orientation.signs 14 0x5183a0419031b58042105398ba8493849184b08443814081a8418031)) = box12133_6_gram169_run0 := by decide +kernel

private theorem box12133_6_gram169_run : box12133_6_gram168_left.bind (run row12133Orientation.signs 14 0x5183a0419031b58042105398ba8493849184b08443814081a8418031) = box12133_6_gram169_run0 :=
  box12133_6_gram169_run0_eq

private def box12133_6_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram169_run0 0 0 4 8 (78189156916851) false).map Grid.toRows)
private def box12133_6_gram169_left : Option (Grid 12) := box12133_6_gram169_leftRows.map Grid.ofRows
private theorem box12133_6_gram169_left_eq : splitChild? row12133Orientation.signs box12133_6_gram169_run0 0 0 4 8 (78189156916851) false = box12133_6_gram169_left := by decide +kernel

private def box12133_6_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram169_run0 0 0 4 8 (78189156916851) true).map Grid.toRows)
private def box12133_6_gram169_right : Option (Grid 12) := box12133_6_gram169_rightRows.map Grid.ofRows
private theorem box12133_6_gram169_right_eq : splitChild? row12133Orientation.signs box12133_6_gram169_run0 0 0 4 8 (78189156916851) true = box12133_6_gram169_right := by decide +kernel

private def box12133_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram169_left.bind (run row12133Orientation.signs 24 0x72b1b231b7212130321021b772b6b243b7a1ba41b731425054b8b498b1985098ba85b384b184918490844381a841a840))).map Grid.toRows)
private def box12133_6_gram170_run0 : Option (Grid 12) := box12133_6_gram170_run0Rows.map Grid.ofRows
private theorem box12133_6_gram170_run0_eq : (box12133_6_gram169_left.bind (run row12133Orientation.signs 24 0x72b1b231b7212130321021b772b6b243b7a1ba41b731425054b8b498b1985098ba85b384b184918490844381a841a840)) = box12133_6_gram170_run0 := by decide +kernel

private theorem box12133_6_gram170_run : box12133_6_gram169_left.bind (run row12133Orientation.signs 24 0x72b1b231b7212130321021b772b6b243b7a1ba41b731425054b8b498b1985098ba85b384b184918490844381a841a840) = box12133_6_gram170_run0 :=
  box12133_6_gram170_run0_eq

def box12133_6_gram170 : Tree 12 := .close 24 0x72b1b231b7212130321021b772b6b243b7a1ba41b731425054b8b498b1985098ba85b384b184918490844381a841a840
private theorem box12133_6_gram170_checked : box12133_6_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram169_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram170_run (by decide +kernel)

private def box12133_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram169_right.bind (run row12133Orientation.signs 20 0x821021b772b682a5a2b1b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_6_gram171_run0 : Option (Grid 12) := box12133_6_gram171_run0Rows.map Grid.ofRows
private theorem box12133_6_gram171_run0_eq : (box12133_6_gram169_right.bind (run row12133Orientation.signs 20 0x821021b772b682a5a2b1b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841)) = box12133_6_gram171_run0 := by decide +kernel

private theorem box12133_6_gram171_run : box12133_6_gram169_right.bind (run row12133Orientation.signs 20 0x821021b772b682a5a2b1b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841) = box12133_6_gram171_run0 :=
  box12133_6_gram171_run0_eq

def box12133_6_gram171 : Tree 12 := .close 20 0x821021b772b682a5a2b1b7a1b2a1ba71a251ba41b7315180b19851985098ba85918490844081a841
private theorem box12133_6_gram171_checked : box12133_6_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram169_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram171_run (by decide +kernel)

def box12133_6_gram169 : Tree 12 := .split 14 0x5183a0419031b58042105398ba8493849184b08443814081a8418031 4 8 (78189156916851) box12133_6_gram170 box12133_6_gram171
private theorem box12133_6_gram169_checked : box12133_6_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram168_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram169_run box12133_6_gram169_left_eq box12133_6_gram169_right_eq box12133_6_gram170_checked box12133_6_gram171_checked

private def box12133_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram168_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_6_gram172_run0 : Option (Grid 12) := box12133_6_gram172_run0Rows.map Grid.ofRows
private theorem box12133_6_gram172_run0_eq : (box12133_6_gram168_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031)) = box12133_6_gram172_run0 := by decide +kernel

private theorem box12133_6_gram172_run : box12133_6_gram168_right.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031) = box12133_6_gram172_run0 :=
  box12133_6_gram172_run0_eq

private def box12133_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram172_run0 0 0 4 8 (78189156916851) false).map Grid.toRows)
private def box12133_6_gram172_left : Option (Grid 12) := box12133_6_gram172_leftRows.map Grid.ofRows
private theorem box12133_6_gram172_left_eq : splitChild? row12133Orientation.signs box12133_6_gram172_run0 0 0 4 8 (78189156916851) false = box12133_6_gram172_left := by decide +kernel

private def box12133_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram172_run0 0 0 4 8 (78189156916851) true).map Grid.toRows)
private def box12133_6_gram172_right : Option (Grid 12) := box12133_6_gram172_rightRows.map Grid.ofRows
private theorem box12133_6_gram172_right_eq : splitChild? row12133Orientation.signs box12133_6_gram172_run0 0 0 4 8 (78189156916851) true = box12133_6_gram172_right := by decide +kernel

private def box12133_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram172_left.bind (run row12133Orientation.signs 27 0xb1a551b4b1a451a4b1a2b5a154a1b2a1ba51a251ba4151a954b851a4b1845183b5a1ba41a94154b8b4985398b198ba85938491844381))).map Grid.toRows)
private def box12133_6_gram173_run0 : Option (Grid 12) := box12133_6_gram173_run0Rows.map Grid.ofRows
private theorem box12133_6_gram173_run0_eq : (box12133_6_gram172_left.bind (run row12133Orientation.signs 27 0xb1a551b4b1a451a4b1a2b5a154a1b2a1ba51a251ba4151a954b851a4b1845183b5a1ba41a94154b8b4985398b198ba85938491844381)) = box12133_6_gram173_run0 := by decide +kernel

private theorem box12133_6_gram173_run : box12133_6_gram172_left.bind (run row12133Orientation.signs 27 0xb1a551b4b1a451a4b1a2b5a154a1b2a1ba51a251ba4151a954b851a4b1845183b5a1ba41a94154b8b4985398b198ba85938491844381) = box12133_6_gram173_run0 :=
  box12133_6_gram173_run0_eq

def box12133_6_gram173 : Tree 12 := .close 27 0xb1a551b4b1a451a4b1a2b5a154a1b2a1ba51a251ba4151a954b851a4b1845183b5a1ba41a94154b8b4985398b198ba85938491844381
private theorem box12133_6_gram173_checked : box12133_6_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram172_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram173_run (by decide +kernel)

private def box12133_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram172_right.bind (run row12133Orientation.signs 17 0x21a5a1b451a4a2b154b8b5985198ba85b5a1ba419580b498b198ba8591849084a841))).map Grid.toRows)
private def box12133_6_gram174_run0 : Option (Grid 12) := box12133_6_gram174_run0Rows.map Grid.ofRows
private theorem box12133_6_gram174_run0_eq : (box12133_6_gram172_right.bind (run row12133Orientation.signs 17 0x21a5a1b451a4a2b154b8b5985198ba85b5a1ba419580b498b198ba8591849084a841)) = box12133_6_gram174_run0 := by decide +kernel

private theorem box12133_6_gram174_run : box12133_6_gram172_right.bind (run row12133Orientation.signs 17 0x21a5a1b451a4a2b154b8b5985198ba85b5a1ba419580b498b198ba8591849084a841) = box12133_6_gram174_run0 :=
  box12133_6_gram174_run0_eq

def box12133_6_gram174 : Tree 12 := .close 17 0x21a5a1b451a4a2b154b8b5985198ba85b5a1ba419580b498b198ba8591849084a841
private theorem box12133_6_gram174_checked : box12133_6_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram174_run (by decide +kernel)

def box12133_6_gram172 : Tree 12 := .split 12 0x51839031b5805398ba8493849184b08443814081a8418031 4 8 (78189156916851) box12133_6_gram173 box12133_6_gram174
private theorem box12133_6_gram172_checked : box12133_6_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram168_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram172_run box12133_6_gram172_left_eq box12133_6_gram172_right_eq box12133_6_gram173_checked box12133_6_gram174_checked

def box12133_6_gram168 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram169 box12133_6_gram172
private theorem box12133_6_gram168_checked : box12133_6_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram167_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram168_run box12133_6_gram168_left_eq box12133_6_gram168_right_eq box12133_6_gram169_checked box12133_6_gram172_checked

private theorem box12133_6_gram175_run : box12133_6_gram167_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram167_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram167_right

private def box12133_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_right 0 0 1 8 (138179019285479) false).map Grid.toRows)
private def box12133_6_gram175_left : Option (Grid 12) := box12133_6_gram175_leftRows.map Grid.ofRows
private theorem box12133_6_gram175_left_eq : splitChild? row12133Orientation.signs box12133_6_gram167_right 0 0 1 8 (138179019285479) false = box12133_6_gram175_left := by decide +kernel

private def box12133_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram167_right 0 0 1 8 (138179019285479) true).map Grid.toRows)
private def box12133_6_gram175_right : Option (Grid 12) := box12133_6_gram175_rightRows.map Grid.ofRows
private theorem box12133_6_gram175_right_eq : splitChild? row12133Orientation.signs box12133_6_gram167_right 0 0 1 8 (138179019285479) true = box12133_6_gram175_right := by decide +kernel

private def box12133_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram175_left.bind (run row12133Orientation.signs 32 0xb052b2a1b581508151a454b8b598ba85b1a4b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b28090b4ba84b1849184b0844081a8418031))).map Grid.toRows)
private def box12133_6_gram176_run0 : Option (Grid 12) := box12133_6_gram176_run0Rows.map Grid.ofRows
private theorem box12133_6_gram176_run0_eq : (box12133_6_gram175_left.bind (run row12133Orientation.signs 32 0xb052b2a1b581508151a454b8b598ba85b1a4b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b28090b4ba84b1849184b0844081a8418031)) = box12133_6_gram176_run0 := by decide +kernel

private theorem box12133_6_gram176_run : box12133_6_gram175_left.bind (run row12133Orientation.signs 32 0xb052b2a1b581508151a454b8b598ba85b1a4b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b28090b4ba84b1849184b0844081a8418031) = box12133_6_gram176_run0 :=
  box12133_6_gram176_run0_eq

def box12133_6_gram176 : Tree 12 := .close 32 0xb052b2a1b581508151a454b8b598ba85b1a4b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b28090b4ba84b1849184b0844081a8418031
private theorem box12133_6_gram176_checked : box12133_6_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram175_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram176_run (by decide +kernel)

private def box12133_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram175_right.bind (run row12133Orientation.signs 32 0xba212130321021baba85b1a4b5a1b2a1ba51a251ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_6_gram177_run0 : Option (Grid 12) := box12133_6_gram177_run0Rows.map Grid.ofRows
private theorem box12133_6_gram177_run0_eq : (box12133_6_gram175_right.bind (run row12133Orientation.signs 32 0xba212130321021baba85b1a4b5a1b2a1ba51a251ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031)) = box12133_6_gram177_run0 := by decide +kernel

private def box12133_6_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram177_run0.bind (run row12133Orientation.signs 1 0xba21))).map Grid.toRows)
private def box12133_6_gram177_run32 : Option (Grid 12) := box12133_6_gram177_run32Rows.map Grid.ofRows
private theorem box12133_6_gram177_run32_eq : (box12133_6_gram177_run0.bind (run row12133Orientation.signs 1 0xba21)) = box12133_6_gram177_run32 := by decide +kernel

private theorem box12133_6_gram177_run : box12133_6_gram175_right.bind (run row12133Orientation.signs 33 0xba212130321021baba85b1a4b5a1b2a1ba51a251ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031) = box12133_6_gram177_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xba212130321021baba85b1a4b5a1b2a1ba51a251ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031 box12133_6_gram177_run0_eq (box12133_6_gram177_run32_eq)

def box12133_6_gram177 : Tree 12 := .close 33 0xba212130321021baba85b1a4b5a1b2a1ba51a251ba41b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_6_gram177_checked : box12133_6_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram175_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram177_run (by decide +kernel)

def box12133_6_gram175 : Tree 12 := .split 0 0x0 1 8 (138179019285479) box12133_6_gram176 box12133_6_gram177
private theorem box12133_6_gram175_checked : box12133_6_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram167_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram175_run box12133_6_gram175_left_eq box12133_6_gram175_right_eq box12133_6_gram176_checked box12133_6_gram177_checked

def box12133_6_gram167 : Tree 12 := .split 1 0xb498 1 10 (89930292986377) box12133_6_gram168 box12133_6_gram175
private theorem box12133_6_gram167_checked : box12133_6_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram147_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram167_run box12133_6_gram167_left_eq box12133_6_gram167_right_eq box12133_6_gram168_checked box12133_6_gram175_checked

def box12133_6_gram147 : Tree 12 := .split 0 0x0 4 8 (58814140639893) box12133_6_gram148 box12133_6_gram167
private theorem box12133_6_gram147_checked : box12133_6_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram147_run box12133_6_gram147_left_eq box12133_6_gram147_right_eq box12133_6_gram148_checked box12133_6_gram167_checked

private def box12133_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram146_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_6_gram178_run0 : Option (Grid 12) := box12133_6_gram178_run0Rows.map Grid.ofRows
private theorem box12133_6_gram178_run0_eq : (box12133_6_gram146_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_6_gram178_run0 := by decide +kernel

private theorem box12133_6_gram178_run : box12133_6_gram146_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_6_gram178_run0 :=
  box12133_6_gram178_run0_eq

private def box12133_6_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram178_run0 0 0 4 8 (62993160844604) false).map Grid.toRows)
private def box12133_6_gram178_left : Option (Grid 12) := box12133_6_gram178_leftRows.map Grid.ofRows
private theorem box12133_6_gram178_left_eq : splitChild? row12133Orientation.signs box12133_6_gram178_run0 0 0 4 8 (62993160844604) false = box12133_6_gram178_left := by decide +kernel

private def box12133_6_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram178_run0 0 0 4 8 (62993160844604) true).map Grid.toRows)
private def box12133_6_gram178_right : Option (Grid 12) := box12133_6_gram178_rightRows.map Grid.ofRows
private theorem box12133_6_gram178_right_eq : splitChild? row12133Orientation.signs box12133_6_gram178_run0 0 0 4 8 (62993160844604) true = box12133_6_gram178_right := by decide +kernel

private def box12133_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram178_left.bind (run row12133Orientation.signs 21 0x51a4b58054b8b031b580b198b384b084518381434381408180314031b18481434381b498918481434381))).map Grid.toRows)
private def box12133_6_gram179_run0 : Option (Grid 12) := box12133_6_gram179_run0Rows.map Grid.ofRows
private theorem box12133_6_gram179_run0_eq : (box12133_6_gram178_left.bind (run row12133Orientation.signs 21 0x51a4b58054b8b031b580b198b384b084518381434381408180314031b18481434381b498918481434381)) = box12133_6_gram179_run0 := by decide +kernel

private theorem box12133_6_gram179_run : box12133_6_gram178_left.bind (run row12133Orientation.signs 21 0x51a4b58054b8b031b580b198b384b084518381434381408180314031b18481434381b498918481434381) = box12133_6_gram179_run0 :=
  box12133_6_gram179_run0_eq

private def box12133_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram179_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram179_left : Option (Grid 12) := box12133_6_gram179_leftRows.map Grid.ofRows
private theorem box12133_6_gram179_left_eq : splitChild? row12133Orientation.signs box12133_6_gram179_run0 0 0 1 10 (89930292986377) false = box12133_6_gram179_left := by decide +kernel

private def box12133_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram179_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram179_right : Option (Grid 12) := box12133_6_gram179_rightRows.map Grid.ofRows
private theorem box12133_6_gram179_right_eq : splitChild? row12133Orientation.signs box12133_6_gram179_run0 0 0 1 10 (89930292986377) true = box12133_6_gram179_right := by decide +kernel

private theorem box12133_6_gram180_run : box12133_6_gram179_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram179_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram179_left

private def box12133_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram179_left 0 0 4 8 (45707654670002) false).map Grid.toRows)
private def box12133_6_gram180_left : Option (Grid 12) := box12133_6_gram180_leftRows.map Grid.ofRows
private theorem box12133_6_gram180_left_eq : splitChild? row12133Orientation.signs box12133_6_gram179_left 0 0 4 8 (45707654670002) false = box12133_6_gram180_left := by decide +kernel

private def box12133_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram179_left 0 0 4 8 (45707654670002) true).map Grid.toRows)
private def box12133_6_gram180_right : Option (Grid 12) := box12133_6_gram180_rightRows.map Grid.ofRows
private theorem box12133_6_gram180_right_eq : splitChild? row12133Orientation.signs box12133_6_gram179_left 0 0 4 8 (45707654670002) true = box12133_6_gram180_right := by decide +kernel

private def box12133_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram180_left.bind (run row12133Orientation.signs 19 0xa1b5b1a5a195ba8551a4b584b5a154a1ba41a94154b851b8b498b198ba8591848143ba81a841))).map Grid.toRows)
private def box12133_6_gram181_run0 : Option (Grid 12) := box12133_6_gram181_run0Rows.map Grid.ofRows
private theorem box12133_6_gram181_run0_eq : (box12133_6_gram180_left.bind (run row12133Orientation.signs 19 0xa1b5b1a5a195ba8551a4b584b5a154a1ba41a94154b851b8b498b198ba8591848143ba81a841)) = box12133_6_gram181_run0 := by decide +kernel

private theorem box12133_6_gram181_run : box12133_6_gram180_left.bind (run row12133Orientation.signs 19 0xa1b5b1a5a195ba8551a4b584b5a154a1ba41a94154b851b8b498b198ba8591848143ba81a841) = box12133_6_gram181_run0 :=
  box12133_6_gram181_run0_eq

def box12133_6_gram181 : Tree 12 := .close 19 0xa1b5b1a5a195ba8551a4b584b5a154a1ba41a94154b851b8b498b198ba8591848143ba81a841
private theorem box12133_6_gram181_checked : box12133_6_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram181_run (by decide +kernel)

private def box12133_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram180_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a251ba41803151a95098b1a5ba8551a4b184b08490845183b5a1ba41a9419031403154b8b4985398b198ba859384b18491848143ba814381a841))).map Grid.toRows)
private def box12133_6_gram182_run0 : Option (Grid 12) := box12133_6_gram182_run0Rows.map Grid.ofRows
private theorem box12133_6_gram182_run0_eq : (box12133_6_gram180_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a15081ba51a251ba41803151a95098b1a5ba8551a4b184b08490845183b5a1ba41a9419031403154b8b4985398b198ba859384b18491848143ba814381a841)) = box12133_6_gram182_run0 := by decide +kernel

private def box12133_6_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram182_run0.bind (run row12133Orientation.signs 2 0xb052b5a1))).map Grid.toRows)
private def box12133_6_gram182_run32 : Option (Grid 12) := box12133_6_gram182_run32Rows.map Grid.ofRows
private theorem box12133_6_gram182_run32_eq : (box12133_6_gram182_run0.bind (run row12133Orientation.signs 2 0xb052b5a1)) = box12133_6_gram182_run32 := by decide +kernel

private theorem box12133_6_gram182_run : box12133_6_gram180_right.bind (run row12133Orientation.signs 34 0xb052b5a1b2a15081ba51a251ba41803151a95098b1a5ba8551a4b184b08490845183b5a1ba41a9419031403154b8b4985398b198ba859384b18491848143ba814381a841) = box12133_6_gram182_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb052b5a1b2a15081ba51a251ba41803151a95098b1a5ba8551a4b184b08490845183b5a1ba41a9419031403154b8b4985398b198ba859384b18491848143ba814381a841 box12133_6_gram182_run0_eq (box12133_6_gram182_run32_eq)

def box12133_6_gram182 : Tree 12 := .close 34 0xb052b5a1b2a15081ba51a251ba41803151a95098b1a5ba8551a4b184b08490845183b5a1ba41a9419031403154b8b4985398b198ba859384b18491848143ba814381a841
private theorem box12133_6_gram182_checked : box12133_6_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram182_run (by decide +kernel)

def box12133_6_gram180 : Tree 12 := .split 0 0x0 4 8 (45707654670002) box12133_6_gram181 box12133_6_gram182
private theorem box12133_6_gram180_checked : box12133_6_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram179_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram180_run box12133_6_gram180_left_eq box12133_6_gram180_right_eq box12133_6_gram181_checked box12133_6_gram182_checked

private def box12133_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram179_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_6_gram183_run0 : Option (Grid 12) := box12133_6_gram183_run0Rows.map Grid.ofRows
private theorem box12133_6_gram183_run0_eq : (box12133_6_gram179_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_6_gram183_run0 := by decide +kernel

private theorem box12133_6_gram183_run : box12133_6_gram179_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_6_gram183_run0 :=
  box12133_6_gram183_run0_eq

def box12133_6_gram183 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_6_gram183_checked : box12133_6_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram179_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram183_run (by decide +kernel)

def box12133_6_gram179 : Tree 12 := .split 21 0x51a4b58054b8b031b580b198b384b084518381434381408180314031b18481434381b498918481434381 1 10 (89930292986377) box12133_6_gram180 box12133_6_gram183
private theorem box12133_6_gram179_checked : box12133_6_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram178_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram179_run box12133_6_gram179_left_eq box12133_6_gram179_right_eq box12133_6_gram180_checked box12133_6_gram183_checked

private def box12133_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram178_right.bind (run row12133Orientation.signs 4 0xba844031b4984381))).map Grid.toRows)
private def box12133_6_gram184_run0 : Option (Grid 12) := box12133_6_gram184_run0Rows.map Grid.ofRows
private theorem box12133_6_gram184_run0_eq : (box12133_6_gram178_right.bind (run row12133Orientation.signs 4 0xba844031b4984381)) = box12133_6_gram184_run0 := by decide +kernel

private theorem box12133_6_gram184_run : box12133_6_gram178_right.bind (run row12133Orientation.signs 4 0xba844031b4984381) = box12133_6_gram184_run0 :=
  box12133_6_gram184_run0_eq

private def box12133_6_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram184_run0 0 0 1 10 (89930292986377) false).map Grid.toRows)
private def box12133_6_gram184_left : Option (Grid 12) := box12133_6_gram184_leftRows.map Grid.ofRows
private theorem box12133_6_gram184_left_eq : splitChild? row12133Orientation.signs box12133_6_gram184_run0 0 0 1 10 (89930292986377) false = box12133_6_gram184_left := by decide +kernel

private def box12133_6_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram184_run0 0 0 1 10 (89930292986377) true).map Grid.toRows)
private def box12133_6_gram184_right : Option (Grid 12) := box12133_6_gram184_rightRows.map Grid.ofRows
private theorem box12133_6_gram184_right_eq : splitChild? row12133Orientation.signs box12133_6_gram184_run0 0 0 1 10 (89930292986377) true = box12133_6_gram184_right := by decide +kernel

private theorem box12133_6_gram185_run : box12133_6_gram184_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram184_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram184_left

private def box12133_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram184_left 0 0 1 8 (183642296086521) false).map Grid.toRows)
private def box12133_6_gram185_left : Option (Grid 12) := box12133_6_gram185_leftRows.map Grid.ofRows
private theorem box12133_6_gram185_left_eq : splitChild? row12133Orientation.signs box12133_6_gram184_left 0 0 1 8 (183642296086521) false = box12133_6_gram185_left := by decide +kernel

private def box12133_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram184_left 0 0 1 8 (183642296086521) true).map Grid.toRows)
private def box12133_6_gram185_right : Option (Grid 12) := box12133_6_gram185_rightRows.map Grid.ofRows
private theorem box12133_6_gram185_right_eq : splitChild? row12133Orientation.signs box12133_6_gram184_left 0 0 1 8 (183642296086521) true = box12133_6_gram185_right := by decide +kernel

private def box12133_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram185_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031))).map Grid.toRows)
private def box12133_6_gram186_run0 : Option (Grid 12) := box12133_6_gram186_run0Rows.map Grid.ofRows
private theorem box12133_6_gram186_run0_eq : (box12133_6_gram185_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031)) = box12133_6_gram186_run0 := by decide +kernel

private theorem box12133_6_gram186_run : box12133_6_gram185_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031) = box12133_6_gram186_run0 :=
  box12133_6_gram186_run0_eq

private def box12133_6_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram186_run0 0 0 4 8 (80278667019206) false).map Grid.toRows)
private def box12133_6_gram186_left : Option (Grid 12) := box12133_6_gram186_leftRows.map Grid.ofRows
private theorem box12133_6_gram186_left_eq : splitChild? row12133Orientation.signs box12133_6_gram186_run0 0 0 4 8 (80278667019206) false = box12133_6_gram186_left := by decide +kernel

private def box12133_6_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram186_run0 0 0 4 8 (80278667019206) true).map Grid.toRows)
private def box12133_6_gram186_right : Option (Grid 12) := box12133_6_gram186_rightRows.map Grid.ofRows
private theorem box12133_6_gram186_right_eq : splitChild? row12133Orientation.signs box12133_6_gram186_run0 0 0 4 8 (80278667019206) true = box12133_6_gram186_right := by decide +kernel

private def box12133_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram186_left.bind (run row12133Orientation.signs 11 0x108551a454b8b5a4ba4154b8b498b198ba859184a841))).map Grid.toRows)
private def box12133_6_gram187_run0 : Option (Grid 12) := box12133_6_gram187_run0Rows.map Grid.ofRows
private theorem box12133_6_gram187_run0_eq : (box12133_6_gram186_left.bind (run row12133Orientation.signs 11 0x108551a454b8b5a4ba4154b8b498b198ba859184a841)) = box12133_6_gram187_run0 := by decide +kernel

private theorem box12133_6_gram187_run : box12133_6_gram186_left.bind (run row12133Orientation.signs 11 0x108551a454b8b5a4ba4154b8b498b198ba859184a841) = box12133_6_gram187_run0 :=
  box12133_6_gram187_run0_eq

def box12133_6_gram187 : Tree 12 := .close 11 0x108551a454b8b5a4ba4154b8b498b198ba859184a841
private theorem box12133_6_gram187_checked : box12133_6_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram186_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram187_run (by decide +kernel)

private def box12133_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram186_right.bind (run row12133Orientation.signs 12 0xb894b4a1ba85a8b4b1a4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_6_gram188_run0 : Option (Grid 12) := box12133_6_gram188_run0Rows.map Grid.ofRows
private theorem box12133_6_gram188_run0_eq : (box12133_6_gram186_right.bind (run row12133Orientation.signs 12 0xb894b4a1ba85a8b4b1a4b5a1ba41b498b198ba859184a841)) = box12133_6_gram188_run0 := by decide +kernel

private theorem box12133_6_gram188_run : box12133_6_gram186_right.bind (run row12133Orientation.signs 12 0xb894b4a1ba85a8b4b1a4b5a1ba41b498b198ba859184a841) = box12133_6_gram188_run0 :=
  box12133_6_gram188_run0_eq

def box12133_6_gram188 : Tree 12 := .close 12 0xb894b4a1ba85a8b4b1a4b5a1ba41b498b198ba859184a841
private theorem box12133_6_gram188_checked : box12133_6_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram186_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram188_run (by decide +kernel)

def box12133_6_gram186 : Tree 12 := .split 10 0xb580b084518340315398ba8493844381a8418031 4 8 (80278667019206) box12133_6_gram187 box12133_6_gram188
private theorem box12133_6_gram186_checked : box12133_6_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram185_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram186_run box12133_6_gram186_left_eq box12133_6_gram186_right_eq box12133_6_gram187_checked box12133_6_gram188_checked

private def box12133_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram185_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a151a454b8ba41b580ba85ba94b04343b1a9414031b580b1985198b3849184b0844381a8418031))).map Grid.toRows)
private def box12133_6_gram189_run0 : Option (Grid 12) := box12133_6_gram189_run0Rows.map Grid.ofRows
private theorem box12133_6_gram189_run0_eq : (box12133_6_gram185_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a151a454b8ba41b580ba85ba94b04343b1a9414031b580b1985198b3849184b0844381a8418031)) = box12133_6_gram189_run0 := by decide +kernel

private theorem box12133_6_gram189_run : box12133_6_gram185_right.bind (run row12133Orientation.signs 23 0x108551a454b8b5a151a454b8ba41b580ba85ba94b04343b1a9414031b580b1985198b3849184b0844381a8418031) = box12133_6_gram189_run0 :=
  box12133_6_gram189_run0_eq

def box12133_6_gram189 : Tree 12 := .close 23 0x108551a454b8b5a151a454b8ba41b580ba85ba94b04343b1a9414031b580b1985198b3849184b0844381a8418031
private theorem box12133_6_gram189_checked : box12133_6_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram185_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram189_run (by decide +kernel)

def box12133_6_gram185 : Tree 12 := .split 0 0x0 1 8 (183642296086521) box12133_6_gram186 box12133_6_gram189
private theorem box12133_6_gram185_checked : box12133_6_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram184_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram185_run box12133_6_gram185_left_eq box12133_6_gram185_right_eq box12133_6_gram186_checked box12133_6_gram189_checked

private def box12133_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram184_right.bind (run row12133Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12133_6_gram190_run0 : Option (Grid 12) := box12133_6_gram190_run0Rows.map Grid.ofRows
private theorem box12133_6_gram190_run0_eq : (box12133_6_gram184_right.bind (run row12133Orientation.signs 1 0x51a4)) = box12133_6_gram190_run0 := by decide +kernel

private theorem box12133_6_gram190_run : box12133_6_gram184_right.bind (run row12133Orientation.signs 1 0x51a4) = box12133_6_gram190_run0 :=
  box12133_6_gram190_run0_eq

private def box12133_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram190_run0 0 0 1 8 (183642296086521) false).map Grid.toRows)
private def box12133_6_gram190_left : Option (Grid 12) := box12133_6_gram190_leftRows.map Grid.ofRows
private theorem box12133_6_gram190_left_eq : splitChild? row12133Orientation.signs box12133_6_gram190_run0 0 0 1 8 (183642296086521) false = box12133_6_gram190_left := by decide +kernel

private def box12133_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram190_run0 0 0 1 8 (183642296086521) true).map Grid.toRows)
private def box12133_6_gram190_right : Option (Grid 12) := box12133_6_gram190_rightRows.map Grid.ofRows
private theorem box12133_6_gram190_right_eq : splitChild? row12133Orientation.signs box12133_6_gram190_run0 0 0 1 8 (183642296086521) true = box12133_6_gram190_right := by decide +kernel

private def box12133_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram190_left.bind (run row12133Orientation.signs 27 0xb1a551a454b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b38493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_6_gram191_run0 : Option (Grid 12) := box12133_6_gram191_run0Rows.map Grid.ofRows
private theorem box12133_6_gram191_run0_eq : (box12133_6_gram190_left.bind (run row12133Orientation.signs 27 0xb1a551a454b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b38493849184b08443814081a8418031)) = box12133_6_gram191_run0 := by decide +kernel

private theorem box12133_6_gram191_run : box12133_6_gram190_left.bind (run row12133Orientation.signs 27 0xb1a551a454b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b38493849184b08443814081a8418031) = box12133_6_gram191_run0 :=
  box12133_6_gram191_run0_eq

def box12133_6_gram191 : Tree 12 := .close 27 0xb1a551a454b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b38493849184b08443814081a8418031
private theorem box12133_6_gram191_checked : box12133_6_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram191_run (by decide +kernel)

private def box12133_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram190_right.bind (run row12133Orientation.signs 17 0xb1a551a454b1b5a1ba41b1a451a454b8ba85b580b19851989184b0844083a8418031))).map Grid.toRows)
private def box12133_6_gram192_run0 : Option (Grid 12) := box12133_6_gram192_run0Rows.map Grid.ofRows
private theorem box12133_6_gram192_run0_eq : (box12133_6_gram190_right.bind (run row12133Orientation.signs 17 0xb1a551a454b1b5a1ba41b1a451a454b8ba85b580b19851989184b0844083a8418031)) = box12133_6_gram192_run0 := by decide +kernel

private theorem box12133_6_gram192_run : box12133_6_gram190_right.bind (run row12133Orientation.signs 17 0xb1a551a454b1b5a1ba41b1a451a454b8ba85b580b19851989184b0844083a8418031) = box12133_6_gram192_run0 :=
  box12133_6_gram192_run0_eq

def box12133_6_gram192 : Tree 12 := .close 17 0xb1a551a454b1b5a1ba41b1a451a454b8ba85b580b19851989184b0844083a8418031
private theorem box12133_6_gram192_checked : box12133_6_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram192_run (by decide +kernel)

def box12133_6_gram190 : Tree 12 := .split 1 0x51a4 1 8 (183642296086521) box12133_6_gram191 box12133_6_gram192
private theorem box12133_6_gram190_checked : box12133_6_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram184_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram190_run box12133_6_gram190_left_eq box12133_6_gram190_right_eq box12133_6_gram191_checked box12133_6_gram192_checked

def box12133_6_gram184 : Tree 12 := .split 4 0xba844031b4984381 1 10 (89930292986377) box12133_6_gram185 box12133_6_gram190
private theorem box12133_6_gram184_checked : box12133_6_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram178_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram184_run box12133_6_gram184_left_eq box12133_6_gram184_right_eq box12133_6_gram185_checked box12133_6_gram190_checked

def box12133_6_gram178 : Tree 12 := .split 1 0x8431 4 8 (62993160844604) box12133_6_gram179 box12133_6_gram184
private theorem box12133_6_gram178_checked : box12133_6_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram146_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram178_run box12133_6_gram178_left_eq box12133_6_gram178_right_eq box12133_6_gram179_checked box12133_6_gram184_checked

def box12133_6_gram146 : Tree 12 := .split 0 0x0 1 8 (160910657686000) box12133_6_gram147 box12133_6_gram178
theorem box12133_6_gram146_checked : box12133_6_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram146_run box12133_6_gram146_left_eq box12133_6_gram146_right_eq box12133_6_gram147_checked box12133_6_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
