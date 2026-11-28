module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_4_gram132_run : box12133_4_gram64_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram64_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram64_right

private def box12133_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram64_right 0 0 1 8 (159850790940001) false).map Grid.toRows)
private def box12133_4_gram132_left : Option (Grid 12) := box12133_4_gram132_leftRows.map Grid.ofRows
private theorem box12133_4_gram132_left_eq : splitChild? row12133Orientation.signs box12133_4_gram64_right 0 0 1 8 (159850790940001) false = box12133_4_gram132_left := by decide +kernel

private def box12133_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram64_right 0 0 1 8 (159850790940001) true).map Grid.toRows)
private def box12133_4_gram132_right : Option (Grid 12) := box12133_4_gram132_rightRows.map Grid.ofRows
private theorem box12133_4_gram132_right_eq : splitChild? row12133Orientation.signs box12133_4_gram64_right 0 0 1 8 (159850790940001) true = box12133_4_gram132_right := by decide +kernel

private theorem box12133_4_gram133_run : box12133_4_gram132_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram132_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram132_left

private def box12133_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram132_left 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram133_left : Option (Grid 12) := box12133_4_gram133_leftRows.map Grid.ofRows
private theorem box12133_4_gram133_left_eq : splitChild? row12133Orientation.signs box12133_4_gram132_left 0 0 4 8 (56947844126972) false = box12133_4_gram133_left := by decide +kernel

private def box12133_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram132_left 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram133_right : Option (Grid 12) := box12133_4_gram133_rightRows.map Grid.ofRows
private theorem box12133_4_gram133_right_eq : splitChild? row12133Orientation.signs box12133_4_gram132_left 0 0 4 8 (56947844126972) true = box12133_4_gram133_right := by decide +kernel

private def box12133_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram133_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_4_gram134_run0 : Option (Grid 12) := box12133_4_gram134_run0Rows.map Grid.ofRows
private theorem box12133_4_gram134_run0_eq : (box12133_4_gram133_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_4_gram134_run0 := by decide +kernel

private theorem box12133_4_gram134_run : box12133_4_gram133_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_4_gram134_run0 :=
  box12133_4_gram134_run0_eq

private def box12133_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram134_left : Option (Grid 12) := box12133_4_gram134_leftRows.map Grid.ofRows
private theorem box12133_4_gram134_left_eq : splitChild? row12133Orientation.signs box12133_4_gram134_run0 0 0 1 10 (88303735957384) false = box12133_4_gram134_left := by decide +kernel

private def box12133_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram134_right : Option (Grid 12) := box12133_4_gram134_rightRows.map Grid.ofRows
private theorem box12133_4_gram134_right_eq : splitChild? row12133Orientation.signs box12133_4_gram134_run0 0 0 1 10 (88303735957384) true = box12133_4_gram134_right := by decide +kernel

private theorem box12133_4_gram135_run : box12133_4_gram134_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram134_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram134_left

private def box12133_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_left 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram135_left : Option (Grid 12) := box12133_4_gram135_leftRows.map Grid.ofRows
private theorem box12133_4_gram135_left_eq : splitChild? row12133Orientation.signs box12133_4_gram134_left 0 0 1 8 (136958655073413) false = box12133_4_gram135_left := by decide +kernel

private def box12133_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_left 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram135_right : Option (Grid 12) := box12133_4_gram135_rightRows.map Grid.ofRows
private theorem box12133_4_gram135_right_eq : splitChild? row12133Orientation.signs box12133_4_gram134_left 0 0 1 8 (136958655073413) true = box12133_4_gram135_right := by decide +kernel

private def box12133_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram135_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_4_gram136_run0 : Option (Grid 12) := box12133_4_gram136_run0Rows.map Grid.ofRows
private theorem box12133_4_gram136_run0_eq : (box12133_4_gram135_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031)) = box12133_4_gram136_run0 := by decide +kernel

private theorem box12133_4_gram136_run : box12133_4_gram135_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031) = box12133_4_gram136_run0 :=
  box12133_4_gram136_run0_eq

private def box12133_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram136_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram136_left : Option (Grid 12) := box12133_4_gram136_leftRows.map Grid.ofRows
private theorem box12133_4_gram136_left_eq : splitChild? row12133Orientation.signs box12133_4_gram136_run0 0 0 4 8 (37426392027441) false = box12133_4_gram136_left := by decide +kernel

private def box12133_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram136_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram136_right : Option (Grid 12) := box12133_4_gram136_rightRows.map Grid.ofRows
private theorem box12133_4_gram136_right_eq : splitChild? row12133Orientation.signs box12133_4_gram136_run0 0 0 4 8 (37426392027441) true = box12133_4_gram136_right := by decide +kernel

private def box12133_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram136_left.bind (run row12133Orientation.signs 20 0xba8551a4b58050a954b8b398a941a041b580421051b8b498b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_4_gram137_run0 : Option (Grid 12) := box12133_4_gram137_run0Rows.map Grid.ofRows
private theorem box12133_4_gram137_run0_eq : (box12133_4_gram136_left.bind (run row12133Orientation.signs 20 0xba8551a4b58050a954b8b398a941a041b580421051b8b498b198b09893849184908443814081a841)) = box12133_4_gram137_run0 := by decide +kernel

private theorem box12133_4_gram137_run : box12133_4_gram136_left.bind (run row12133Orientation.signs 20 0xba8551a4b58050a954b8b398a941a041b580421051b8b498b198b09893849184908443814081a841) = box12133_4_gram137_run0 :=
  box12133_4_gram137_run0_eq

private def box12133_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram137_run0 0 0 1 10 (76570603285805) false).map Grid.toRows)
private def box12133_4_gram137_left : Option (Grid 12) := box12133_4_gram137_leftRows.map Grid.ofRows
private theorem box12133_4_gram137_left_eq : splitChild? row12133Orientation.signs box12133_4_gram137_run0 0 0 1 10 (76570603285805) false = box12133_4_gram137_left := by decide +kernel

private def box12133_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram137_run0 0 0 1 10 (76570603285805) true).map Grid.toRows)
private def box12133_4_gram137_right : Option (Grid 12) := box12133_4_gram137_rightRows.map Grid.ofRows
private theorem box12133_4_gram137_right_eq : splitChild? row12133Orientation.signs box12133_4_gram137_run0 0 0 1 10 (76570603285805) true = box12133_4_gram137_right := by decide +kernel

private def box12133_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram137_left.bind (run row12133Orientation.signs 32 0x80b990b8b0626032b2312130321021baa28582402130421042a5ba853240213054b842a5b5a1324054b842a5ba85b5a151a954b882a5ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_4_gram138_run0 : Option (Grid 12) := box12133_4_gram138_run0Rows.map Grid.ofRows
private theorem box12133_4_gram138_run0_eq : (box12133_4_gram137_left.bind (run row12133Orientation.signs 32 0x80b990b8b0626032b2312130321021baa28582402130421042a5ba853240213054b842a5b5a1324054b842a5ba85b5a151a954b882a5ba85b5a1ba81a941a841)) = box12133_4_gram138_run0 := by decide +kernel

private theorem box12133_4_gram138_run : box12133_4_gram137_left.bind (run row12133Orientation.signs 32 0x80b990b8b0626032b2312130321021baa28582402130421042a5ba853240213054b842a5b5a1324054b842a5ba85b5a151a954b882a5ba85b5a1ba81a941a841) = box12133_4_gram138_run0 :=
  box12133_4_gram138_run0_eq

def box12133_4_gram138 : Tree 12 := .close 32 0x80b990b8b0626032b2312130321021baa28582402130421042a5ba853240213054b842a5b5a1324054b842a5ba85b5a151a954b882a5ba85b5a1ba81a941a841
private theorem box12133_4_gram138_checked : box12133_4_gram138.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram137_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram138_run (by decide +kernel)

private def box12133_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram137_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a251b031b180b1302130321021bab052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_4_gram139_run0 : Option (Grid 12) := box12133_4_gram139_run0Rows.map Grid.ofRows
private theorem box12133_4_gram139_run0_eq : (box12133_4_gram137_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a251b031b180b1302130321021bab052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041)) = box12133_4_gram139_run0 := by decide +kernel

private theorem box12133_4_gram139_run : box12133_4_gram137_right.bind (run row12133Orientation.signs 22 0xb052b5a1b2a1a251b031b180b1302130321021bab052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041) = box12133_4_gram139_run0 :=
  box12133_4_gram139_run0_eq

def box12133_4_gram139 : Tree 12 := .close 22 0xb052b5a1b2a1a251b031b180b1302130321021bab052b5a1b2a1a25151a950a9ba85b5a1ba81a941a841a041
private theorem box12133_4_gram139_checked : box12133_4_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram137_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram139_run (by decide +kernel)

def box12133_4_gram137 : Tree 12 := .split 20 0xba8551a4b58050a954b8b398a941a041b580421051b8b498b198b09893849184908443814081a841 1 10 (76570603285805) box12133_4_gram138 box12133_4_gram139
private theorem box12133_4_gram137_checked : box12133_4_gram137.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram136_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram137_run box12133_4_gram137_left_eq box12133_4_gram137_right_eq box12133_4_gram138_checked box12133_4_gram139_checked

private def box12133_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram136_right.bind (run row12133Orientation.signs 24 0xb062b2a1a251ba8551a460b3a84054b8b0845183ba41a041b580b4985398b198b098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_4_gram140_run0 : Option (Grid 12) := box12133_4_gram140_run0Rows.map Grid.ofRows
private theorem box12133_4_gram140_run0_eq : (box12133_4_gram136_right.bind (run row12133Orientation.signs 24 0xb062b2a1a251ba8551a460b3a84054b8b0845183ba41a041b580b4985398b198b098938491849084ba8143814081a841)) = box12133_4_gram140_run0 := by decide +kernel

private theorem box12133_4_gram140_run : box12133_4_gram136_right.bind (run row12133Orientation.signs 24 0xb062b2a1a251ba8551a460b3a84054b8b0845183ba41a041b580b4985398b198b098938491849084ba8143814081a841) = box12133_4_gram140_run0 :=
  box12133_4_gram140_run0_eq

def box12133_4_gram140 : Tree 12 := .close 24 0xb062b2a1a251ba8551a460b3a84054b8b0845183ba41a041b580b4985398b198b098938491849084ba8143814081a841
private theorem box12133_4_gram140_checked : box12133_4_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram136_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram140_run (by decide +kernel)

def box12133_4_gram136 : Tree 12 := .split 8 0x509890819031b1989384938143818031 4 8 (37426392027441) box12133_4_gram137 box12133_4_gram140
private theorem box12133_4_gram136_checked : box12133_4_gram136.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram135_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram136_run box12133_4_gram136_left_eq box12133_4_gram136_right_eq box12133_4_gram137_checked box12133_4_gram140_checked

private def box12133_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram135_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031))).map Grid.toRows)
private def box12133_4_gram141_run0 : Option (Grid 12) := box12133_4_gram141_run0Rows.map Grid.ofRows
private theorem box12133_4_gram141_run0_eq : (box12133_4_gram135_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031)) = box12133_4_gram141_run0 := by decide +kernel

private theorem box12133_4_gram141_run : box12133_4_gram135_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918493818031) = box12133_4_gram141_run0 :=
  box12133_4_gram141_run0_eq

private def box12133_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram141_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram141_left : Option (Grid 12) := box12133_4_gram141_leftRows.map Grid.ofRows
private theorem box12133_4_gram141_left_eq : splitChild? row12133Orientation.signs box12133_4_gram141_run0 0 0 4 8 (37426392027441) false = box12133_4_gram141_left := by decide +kernel

private def box12133_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram141_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram141_right : Option (Grid 12) := box12133_4_gram141_rightRows.map Grid.ofRows
private theorem box12133_4_gram141_right_eq : splitChild? row12133Orientation.signs box12133_4_gram141_run0 0 0 4 8 (37426392027441) true = box12133_4_gram141_right := by decide +kernel

private def box12133_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram141_left.bind (run row12133Orientation.signs 31 0x80b990b8b052b2a1b581a251ba41903151a950a95098ba85b4819381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841))).map Grid.toRows)
private def box12133_4_gram142_run0 : Option (Grid 12) := box12133_4_gram142_run0Rows.map Grid.ofRows
private theorem box12133_4_gram142_run0_eq : (box12133_4_gram141_left.bind (run row12133Orientation.signs 31 0x80b990b8b052b2a1b581a251ba41903151a950a95098ba85b4819381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841)) = box12133_4_gram142_run0 := by decide +kernel

private theorem box12133_4_gram142_run : box12133_4_gram141_left.bind (run row12133Orientation.signs 31 0x80b990b8b052b2a1b581a251ba41903151a950a95098ba85b4819381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841) = box12133_4_gram142_run0 :=
  box12133_4_gram142_run0_eq

def box12133_4_gram142 : Tree 12 := .close 31 0x80b990b8b052b2a1b581a251ba41903151a950a95098ba85b4819381a941a04190314031b58051b8b198b09851a49384918490845483ba8143814081a841
private theorem box12133_4_gram142_checked : box12133_4_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram141_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram142_run (by decide +kernel)

private def box12133_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram141_right.bind (run row12133Orientation.signs 29 0x43b2b4324251b2312130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_4_gram143_run0 : Option (Grid 12) := box12133_4_gram143_run0Rows.map Grid.ofRows
private theorem box12133_4_gram143_run0_eq : (box12133_4_gram141_right.bind (run row12133Orientation.signs 29 0x43b2b4324251b2312130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841)) = box12133_4_gram143_run0 := by decide +kernel

private theorem box12133_4_gram143_run : box12133_4_gram141_right.bind (run row12133Orientation.signs 29 0x43b2b4324251b2312130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841) = box12133_4_gram143_run0 :=
  box12133_4_gram143_run0_eq

def box12133_4_gram143 : Tree 12 := .close 29 0x43b2b4324251b2312130321021ba54b8ba85b5a154a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_4_gram143_checked : box12133_4_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram141_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram143_run (by decide +kernel)

def box12133_4_gram141 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918493818031 4 8 (37426392027441) box12133_4_gram142 box12133_4_gram143
private theorem box12133_4_gram141_checked : box12133_4_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram135_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram141_run box12133_4_gram141_left_eq box12133_4_gram141_right_eq box12133_4_gram142_checked box12133_4_gram143_checked

def box12133_4_gram135 : Tree 12 := .split 0 0x0 1 8 (136958655073413) box12133_4_gram136 box12133_4_gram141
private theorem box12133_4_gram135_checked : box12133_4_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram135_run box12133_4_gram135_left_eq box12133_4_gram135_right_eq box12133_4_gram136_checked box12133_4_gram141_checked

private theorem box12133_4_gram144_run : box12133_4_gram134_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram134_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram134_right

private def box12133_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_right 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram144_left : Option (Grid 12) := box12133_4_gram144_leftRows.map Grid.ofRows
private theorem box12133_4_gram144_left_eq : splitChild? row12133Orientation.signs box12133_4_gram134_right 0 0 1 8 (136958655073413) false = box12133_4_gram144_left := by decide +kernel

private def box12133_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram134_right 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram144_right : Option (Grid 12) := box12133_4_gram144_rightRows.map Grid.ofRows
private theorem box12133_4_gram144_right_eq : splitChild? row12133Orientation.signs box12133_4_gram134_right 0 0 1 8 (136958655073413) true = box12133_4_gram144_right := by decide +kernel

private def box12133_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram144_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_4_gram145_run0 : Option (Grid 12) := box12133_4_gram145_run0Rows.map Grid.ofRows
private theorem box12133_4_gram145_run0_eq : (box12133_4_gram144_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_4_gram145_run0 := by decide +kernel

private theorem box12133_4_gram145_run : box12133_4_gram144_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_4_gram145_run0 :=
  box12133_4_gram145_run0_eq

private def box12133_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram145_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram145_left : Option (Grid 12) := box12133_4_gram145_leftRows.map Grid.ofRows
private theorem box12133_4_gram145_left_eq : splitChild? row12133Orientation.signs box12133_4_gram145_run0 0 0 4 8 (37426392027441) false = box12133_4_gram145_left := by decide +kernel

private def box12133_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram145_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram145_right : Option (Grid 12) := box12133_4_gram145_rightRows.map Grid.ofRows
private theorem box12133_4_gram145_right_eq : splitChild? row12133Orientation.signs box12133_4_gram145_run0 0 0 4 8 (37426392027441) true = box12133_4_gram145_right := by decide +kernel

private def box12133_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram145_left.bind (run row12133Orientation.signs 32 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581a2514251324054b842a5ba8551a4b543425154b8538454a1b580531051a950a951a4ba81a941a04154b851b8b498b398b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_4_gram146_run0 : Option (Grid 12) := box12133_4_gram146_run0Rows.map Grid.ofRows
private theorem box12133_4_gram146_run0_eq : (box12133_4_gram145_left.bind (run row12133Orientation.signs 32 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581a2514251324054b842a5ba8551a4b543425154b8538454a1b580531051a950a951a4ba81a941a04154b851b8b498b398b198b09893849184908443814081a841)) = box12133_4_gram146_run0 := by decide +kernel

private def box12133_4_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram146_run0.bind (run row12133Orientation.signs 17 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581))).map Grid.toRows)
private def box12133_4_gram146_run32 : Option (Grid 12) := box12133_4_gram146_run32Rows.map Grid.ofRows
private theorem box12133_4_gram146_run32_eq : (box12133_4_gram146_run0.bind (run row12133Orientation.signs 17 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581)) = box12133_4_gram146_run32 := by decide +kernel

private theorem box12133_4_gram146_run : box12133_4_gram145_left.bind (run row12133Orientation.signs 49 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581a2514251324054b842a5ba8551a4b543425154b8538454a1b580531051a950a951a4ba81a941a04154b851b8b498b398b198b09893849184908443814081a841) = box12133_4_gram146_run32 :=
  run_from_eq row12133Orientation.signs 32 17 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581a2514251324054b842a5ba8551a4b543425154b8538454a1b580531051a950a951a4ba81a941a04154b851b8b498b398b198b09893849184908443814081a841 box12133_4_gram146_run0_eq (box12133_4_gram146_run32_eq)

def box12133_4_gram146 : Tree 12 := .close 49 0xb321b180b1302130321021bab19881a5ba85a28551a4b5848243b05254a1b2a1b581a2514251324054b842a5ba8551a4b543425154b8538454a1b580531051a950a951a4ba81a941a04154b851b8b498b398b198b09893849184908443814081a841
private theorem box12133_4_gram146_checked : box12133_4_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram145_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram146_run (by decide +kernel)

private def box12133_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram145_right.bind (run row12133Orientation.signs 23 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba81a841))).map Grid.toRows)
private def box12133_4_gram147_run0 : Option (Grid 12) := box12133_4_gram147_run0Rows.map Grid.ofRows
private theorem box12133_4_gram147_run0_eq : (box12133_4_gram145_right.bind (run row12133Orientation.signs 23 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba81a841)) = box12133_4_gram147_run0 := by decide +kernel

private theorem box12133_4_gram147_run : box12133_4_gram145_right.bind (run row12133Orientation.signs 23 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba81a841) = box12133_4_gram147_run0 :=
  box12133_4_gram147_run0_eq

def box12133_4_gram147 : Tree 12 := .close 23 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba81a841
private theorem box12133_4_gram147_checked : box12133_4_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram147_run (by decide +kernel)

def box12133_4_gram145 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (37426392027441) box12133_4_gram146 box12133_4_gram147
private theorem box12133_4_gram145_checked : box12133_4_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram145_run box12133_4_gram145_left_eq box12133_4_gram145_right_eq box12133_4_gram146_checked box12133_4_gram147_checked

private def box12133_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram144_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_4_gram148_run0 : Option (Grid 12) := box12133_4_gram148_run0Rows.map Grid.ofRows
private theorem box12133_4_gram148_run0_eq : (box12133_4_gram144_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_4_gram148_run0 := by decide +kernel

private theorem box12133_4_gram148_run : box12133_4_gram144_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_4_gram148_run0 :=
  box12133_4_gram148_run0_eq

private def box12133_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram148_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram148_left : Option (Grid 12) := box12133_4_gram148_leftRows.map Grid.ofRows
private theorem box12133_4_gram148_left_eq : splitChild? row12133Orientation.signs box12133_4_gram148_run0 0 0 4 8 (37426392027441) false = box12133_4_gram148_left := by decide +kernel

private def box12133_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram148_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram148_right : Option (Grid 12) := box12133_4_gram148_rightRows.map Grid.ofRows
private theorem box12133_4_gram148_right_eq : splitChild? row12133Orientation.signs box12133_4_gram148_run0 0 0 4 8 (37426392027441) true = box12133_4_gram148_right := by decide +kernel

private def box12133_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram148_left.bind (run row12133Orientation.signs 6 0x805151a9a94151a491845483))).map Grid.toRows)
private def box12133_4_gram149_run0 : Option (Grid 12) := box12133_4_gram149_run0Rows.map Grid.ofRows
private theorem box12133_4_gram149_run0_eq : (box12133_4_gram148_left.bind (run row12133Orientation.signs 6 0x805151a9a94151a491845483)) = box12133_4_gram149_run0 := by decide +kernel

private theorem box12133_4_gram149_run : box12133_4_gram148_left.bind (run row12133Orientation.signs 6 0x805151a9a94151a491845483) = box12133_4_gram149_run0 :=
  box12133_4_gram149_run0_eq

def box12133_4_gram149 : Tree 12 := .close 6 0x805151a9a94151a491845483
private theorem box12133_4_gram149_checked : box12133_4_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram149_run (by decide +kernel)

private def box12133_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram148_right.bind (run row12133Orientation.signs 28 0x408550b4b584b08440b3b052b5a154a1b2a150a1a251ba4151a4b384b1845183a04154b8b49853985098ba8593849084ba8143814081a841))).map Grid.toRows)
private def box12133_4_gram150_run0 : Option (Grid 12) := box12133_4_gram150_run0Rows.map Grid.ofRows
private theorem box12133_4_gram150_run0_eq : (box12133_4_gram148_right.bind (run row12133Orientation.signs 28 0x408550b4b584b08440b3b052b5a154a1b2a150a1a251ba4151a4b384b1845183a04154b8b49853985098ba8593849084ba8143814081a841)) = box12133_4_gram150_run0 := by decide +kernel

private theorem box12133_4_gram150_run : box12133_4_gram148_right.bind (run row12133Orientation.signs 28 0x408550b4b584b08440b3b052b5a154a1b2a150a1a251ba4151a4b384b1845183a04154b8b49853985098ba8593849084ba8143814081a841) = box12133_4_gram150_run0 :=
  box12133_4_gram150_run0_eq

def box12133_4_gram150 : Tree 12 := .close 28 0x408550b4b584b08440b3b052b5a154a1b2a150a1a251ba4151a4b384b1845183a04154b8b49853985098ba8593849084ba8143814081a841
private theorem box12133_4_gram150_checked : box12133_4_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram150_run (by decide +kernel)

def box12133_4_gram148 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (37426392027441) box12133_4_gram149 box12133_4_gram150
private theorem box12133_4_gram148_checked : box12133_4_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram148_run box12133_4_gram148_left_eq box12133_4_gram148_right_eq box12133_4_gram149_checked box12133_4_gram150_checked

def box12133_4_gram144 : Tree 12 := .split 0 0x0 1 8 (136958655073413) box12133_4_gram145 box12133_4_gram148
private theorem box12133_4_gram144_checked : box12133_4_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram134_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram144_run box12133_4_gram144_left_eq box12133_4_gram144_right_eq box12133_4_gram145_checked box12133_4_gram148_checked

def box12133_4_gram134 : Tree 12 := .split 1 0x9184 1 10 (88303735957384) box12133_4_gram135 box12133_4_gram144
private theorem box12133_4_gram134_checked : box12133_4_gram134.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram134_run box12133_4_gram134_left_eq box12133_4_gram134_right_eq box12133_4_gram135_checked box12133_4_gram144_checked

private def box12133_4_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram133_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_4_gram151_run0 : Option (Grid 12) := box12133_4_gram151_run0Rows.map Grid.ofRows
private theorem box12133_4_gram151_run0_eq : (box12133_4_gram133_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_4_gram151_run0 := by decide +kernel

private theorem box12133_4_gram151_run : box12133_4_gram133_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_4_gram151_run0 :=
  box12133_4_gram151_run0_eq

private def box12133_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram151_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram151_left : Option (Grid 12) := box12133_4_gram151_leftRows.map Grid.ofRows
private theorem box12133_4_gram151_left_eq : splitChild? row12133Orientation.signs box12133_4_gram151_run0 0 0 1 10 (88303735957384) false = box12133_4_gram151_left := by decide +kernel

private def box12133_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram151_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram151_right : Option (Grid 12) := box12133_4_gram151_rightRows.map Grid.ofRows
private theorem box12133_4_gram151_right_eq : splitChild? row12133Orientation.signs box12133_4_gram151_run0 0 0 1 10 (88303735957384) true = box12133_4_gram151_right := by decide +kernel

private def box12133_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram151_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_4_gram152_run0 : Option (Grid 12) := box12133_4_gram152_run0Rows.map Grid.ofRows
private theorem box12133_4_gram152_run0_eq : (box12133_4_gram151_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_4_gram152_run0 := by decide +kernel

private theorem box12133_4_gram152_run : box12133_4_gram151_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_4_gram152_run0 :=
  box12133_4_gram152_run0_eq

private def box12133_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram152_run0 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram152_left : Option (Grid 12) := box12133_4_gram152_leftRows.map Grid.ofRows
private theorem box12133_4_gram152_left_eq : splitChild? row12133Orientation.signs box12133_4_gram152_run0 0 0 1 8 (136958655073413) false = box12133_4_gram152_left := by decide +kernel

private def box12133_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram152_run0 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram152_right : Option (Grid 12) := box12133_4_gram152_rightRows.map Grid.ofRows
private theorem box12133_4_gram152_right_eq : splitChild? row12133Orientation.signs box12133_4_gram152_run0 0 0 1 8 (136958655073413) true = box12133_4_gram152_right := by decide +kernel

private def box12133_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram152_left.bind (run row12133Orientation.signs 32 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85b5a1b27172b651a4b7a154b8ba85b5a1ba715198ba8551a49580a84054b89084b243ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram153_run0 : Option (Grid 12) := box12133_4_gram153_run0Rows.map Grid.ofRows
private theorem box12133_4_gram153_run0_eq : (box12133_4_gram152_left.bind (run row12133Orientation.signs 32 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85b5a1b27172b651a4b7a154b8ba85b5a1ba715198ba8551a49580a84054b89084b243ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031)) = box12133_4_gram153_run0 := by decide +kernel

private def box12133_4_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram153_run0.bind (run row12133Orientation.signs 13 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85))).map Grid.toRows)
private def box12133_4_gram153_run32 : Option (Grid 12) := box12133_4_gram153_run32Rows.map Grid.ofRows
private theorem box12133_4_gram153_run32_eq : (box12133_4_gram153_run0.bind (run row12133Orientation.signs 13 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85)) = box12133_4_gram153_run32 := by decide +kernel

private theorem box12133_4_gram153_run : box12133_4_gram152_left.bind (run row12133Orientation.signs 45 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85b5a1b27172b651a4b7a154b8ba85b5a1ba715198ba8551a49580a84054b89084b243ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031) = box12133_4_gram153_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85b5a1b27172b651a4b7a154b8ba85b5a1ba715198ba8551a49580a84054b89084b243ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031 box12133_4_gram153_run0_eq (box12133_4_gram153_run32_eq)

def box12133_4_gram153 : Tree 12 := .close 45 0xa152a2b12130321021b772b651a4b7a1b27154b8b59872b6ba85b5a1b27172b651a4b7a154b8ba85b5a1ba715198ba8551a49580a84054b89084b243ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031
private theorem box12133_4_gram153_checked : box12133_4_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram152_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram153_run (by decide +kernel)

private def box12133_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram152_right.bind (run row12133Orientation.signs 14 0xa6b75183ba41b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram154_run0 : Option (Grid 12) := box12133_4_gram154_run0Rows.map Grid.ofRows
private theorem box12133_4_gram154_run0_eq : (box12133_4_gram152_right.bind (run row12133Orientation.signs 14 0xa6b75183ba41b5805398b198ba8493849184b08443814081a8418031)) = box12133_4_gram154_run0 := by decide +kernel

private theorem box12133_4_gram154_run : box12133_4_gram152_right.bind (run row12133Orientation.signs 14 0xa6b75183ba41b5805398b198ba8493849184b08443814081a8418031) = box12133_4_gram154_run0 :=
  box12133_4_gram154_run0_eq

private def box12133_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram154_run0 0 0 4 8 (76469296226503) false).map Grid.toRows)
private def box12133_4_gram154_left : Option (Grid 12) := box12133_4_gram154_leftRows.map Grid.ofRows
private theorem box12133_4_gram154_left_eq : splitChild? row12133Orientation.signs box12133_4_gram154_run0 0 0 4 8 (76469296226503) false = box12133_4_gram154_left := by decide +kernel

private def box12133_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram154_run0 0 0 4 8 (76469296226503) true).map Grid.toRows)
private def box12133_4_gram154_right : Option (Grid 12) := box12133_4_gram154_rightRows.map Grid.ofRows
private theorem box12133_4_gram154_right_eq : splitChild? row12133Orientation.signs box12133_4_gram154_run0 0 0 4 8 (76469296226503) true = box12133_4_gram154_right := by decide +kernel

private def box12133_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram154_left.bind (run row12133Orientation.signs 18 0x51a4519454a151a954b851a45183b5a1ba41a94154b8b4985398b198ba85938491844381))).map Grid.toRows)
private def box12133_4_gram155_run0 : Option (Grid 12) := box12133_4_gram155_run0Rows.map Grid.ofRows
private theorem box12133_4_gram155_run0_eq : (box12133_4_gram154_left.bind (run row12133Orientation.signs 18 0x51a4519454a151a954b851a45183b5a1ba41a94154b8b4985398b198ba85938491844381)) = box12133_4_gram155_run0 := by decide +kernel

private theorem box12133_4_gram155_run : box12133_4_gram154_left.bind (run row12133Orientation.signs 18 0x51a4519454a151a954b851a45183b5a1ba41a94154b8b4985398b198ba85938491844381) = box12133_4_gram155_run0 :=
  box12133_4_gram155_run0_eq

def box12133_4_gram155 : Tree 12 := .close 18 0x51a4519454a151a954b851a45183b5a1ba41a94154b8b4985398b198ba85938491844381
private theorem box12133_4_gram155_checked : box12133_4_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram154_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram155_run (by decide +kernel)

private def box12133_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram154_right.bind (run row12133Orientation.signs 19 0xb3212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b384918443814081a841))).map Grid.toRows)
private def box12133_4_gram156_run0 : Option (Grid 12) := box12133_4_gram156_run0Rows.map Grid.ofRows
private theorem box12133_4_gram156_run0_eq : (box12133_4_gram154_right.bind (run row12133Orientation.signs 19 0xb3212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b384918443814081a841)) = box12133_4_gram156_run0 := by decide +kernel

private theorem box12133_4_gram156_run : box12133_4_gram154_right.bind (run row12133Orientation.signs 19 0xb3212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b384918443814081a841) = box12133_4_gram156_run0 :=
  box12133_4_gram156_run0_eq

def box12133_4_gram156 : Tree 12 := .close 19 0xb3212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b384918443814081a841
private theorem box12133_4_gram156_checked : box12133_4_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram156_run (by decide +kernel)

def box12133_4_gram154 : Tree 12 := .split 14 0xa6b75183ba41b5805398b198ba8493849184b08443814081a8418031 4 8 (76469296226503) box12133_4_gram155 box12133_4_gram156
private theorem box12133_4_gram154_checked : box12133_4_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram154_run box12133_4_gram154_left_eq box12133_4_gram154_right_eq box12133_4_gram155_checked box12133_4_gram156_checked

def box12133_4_gram152 : Tree 12 := .split 1 0x42a1 1 8 (136958655073413) box12133_4_gram153 box12133_4_gram154
private theorem box12133_4_gram152_checked : box12133_4_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram152_run box12133_4_gram152_left_eq box12133_4_gram152_right_eq box12133_4_gram153_checked box12133_4_gram154_checked

private theorem box12133_4_gram157_run : box12133_4_gram151_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram151_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram151_right

private def box12133_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram151_right 0 0 1 8 (136958655073413) false).map Grid.toRows)
private def box12133_4_gram157_left : Option (Grid 12) := box12133_4_gram157_leftRows.map Grid.ofRows
private theorem box12133_4_gram157_left_eq : splitChild? row12133Orientation.signs box12133_4_gram151_right 0 0 1 8 (136958655073413) false = box12133_4_gram157_left := by decide +kernel

private def box12133_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram151_right 0 0 1 8 (136958655073413) true).map Grid.toRows)
private def box12133_4_gram157_right : Option (Grid 12) := box12133_4_gram157_rightRows.map Grid.ofRows
private theorem box12133_4_gram157_right_eq : splitChild? row12133Orientation.signs box12133_4_gram151_right 0 0 1 8 (136958655073413) true = box12133_4_gram157_right := by decide +kernel

private def box12133_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram157_left.bind (run row12133Orientation.signs 32 0xa052a2b1b2a15081a251a051ba41b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a4958054b85098ba8590849031b580ba849384b1849184b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram158_run0 : Option (Grid 12) := box12133_4_gram158_run0Rows.map Grid.ofRows
private theorem box12133_4_gram158_run0_eq : (box12133_4_gram157_left.bind (run row12133Orientation.signs 32 0xa052a2b1b2a15081a251a051ba41b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a4958054b85098ba8590849031b580ba849384b1849184b08443814081a8418031)) = box12133_4_gram158_run0 := by decide +kernel

private def box12133_4_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram158_run0.bind (run row12133Orientation.signs 3 0xa052a2b1b2a1))).map Grid.toRows)
private def box12133_4_gram158_run32 : Option (Grid 12) := box12133_4_gram158_run32Rows.map Grid.ofRows
private theorem box12133_4_gram158_run32_eq : (box12133_4_gram158_run0.bind (run row12133Orientation.signs 3 0xa052a2b1b2a1)) = box12133_4_gram158_run32 := by decide +kernel

private theorem box12133_4_gram158_run : box12133_4_gram157_left.bind (run row12133Orientation.signs 35 0xa052a2b1b2a15081a251a051ba41b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a4958054b85098ba8590849031b580ba849384b1849184b08443814081a8418031) = box12133_4_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xa052a2b1b2a15081a251a051ba41b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a4958054b85098ba8590849031b580ba849384b1849184b08443814081a8418031 box12133_4_gram158_run0_eq (box12133_4_gram158_run32_eq)

def box12133_4_gram158 : Tree 12 := .close 35 0xa052a2b1b2a15081a251a051ba41b1989185b1a451a454b8b598ba85b5a1ba415198b1a451a4958054b85098ba8590849031b580ba849384b1849184b08443814081a8418031
private theorem box12133_4_gram158_checked : box12133_4_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram158_run (by decide +kernel)

private def box12133_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram157_right.bind (run row12133Orientation.signs 26 0xba51ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram159_run0 : Option (Grid 12) := box12133_4_gram159_run0Rows.map Grid.ofRows
private theorem box12133_4_gram159_run0_eq : (box12133_4_gram157_right.bind (run row12133Orientation.signs 26 0xba51ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031)) = box12133_4_gram159_run0 := by decide +kernel

private theorem box12133_4_gram159_run : box12133_4_gram157_right.bind (run row12133Orientation.signs 26 0xba51ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031) = box12133_4_gram159_run0 :=
  box12133_4_gram159_run0_eq

def box12133_4_gram159 : Tree 12 := .close 26 0xba51ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_4_gram159_checked : box12133_4_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram157_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram159_run (by decide +kernel)

def box12133_4_gram157 : Tree 12 := .split 0 0x0 1 8 (136958655073413) box12133_4_gram158 box12133_4_gram159
private theorem box12133_4_gram157_checked : box12133_4_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram151_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram157_run box12133_4_gram157_left_eq box12133_4_gram157_right_eq box12133_4_gram158_checked box12133_4_gram159_checked

def box12133_4_gram151 : Tree 12 := .split 1 0xb498 1 10 (88303735957384) box12133_4_gram152 box12133_4_gram157
private theorem box12133_4_gram151_checked : box12133_4_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram133_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram151_run box12133_4_gram151_left_eq box12133_4_gram151_right_eq box12133_4_gram152_checked box12133_4_gram157_checked

def box12133_4_gram133 : Tree 12 := .split 0 0x0 4 8 (56947844126972) box12133_4_gram134 box12133_4_gram151
private theorem box12133_4_gram133_checked : box12133_4_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram133_run box12133_4_gram133_left_eq box12133_4_gram133_right_eq box12133_4_gram134_checked box12133_4_gram151_checked

private def box12133_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram132_right.bind (run row12133Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box12133_4_gram160_run0 : Option (Grid 12) := box12133_4_gram160_run0Rows.map Grid.ofRows
private theorem box12133_4_gram160_run0_eq : (box12133_4_gram132_right.bind (run row12133Orientation.signs 2 0x84318031)) = box12133_4_gram160_run0 := by decide +kernel

private theorem box12133_4_gram160_run : box12133_4_gram132_right.bind (run row12133Orientation.signs 2 0x84318031) = box12133_4_gram160_run0 :=
  box12133_4_gram160_run0_eq

private def box12133_4_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram160_run0 0 0 4 8 (61383056090922) false).map Grid.toRows)
private def box12133_4_gram160_left : Option (Grid 12) := box12133_4_gram160_leftRows.map Grid.ofRows
private theorem box12133_4_gram160_left_eq : splitChild? row12133Orientation.signs box12133_4_gram160_run0 0 0 4 8 (61383056090922) false = box12133_4_gram160_left := by decide +kernel

private def box12133_4_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram160_run0 0 0 4 8 (61383056090922) true).map Grid.toRows)
private def box12133_4_gram160_right : Option (Grid 12) := box12133_4_gram160_rightRows.map Grid.ofRows
private theorem box12133_4_gram160_right_eq : splitChild? row12133Orientation.signs box12133_4_gram160_run0 0 0 4 8 (61383056090922) true = box12133_4_gram160_right := by decide +kernel

private def box12133_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram160_left.bind (run row12133Orientation.signs 18 0x51a454b8b5805183b03180315398b198b38481439381438181434381b498918481434381))).map Grid.toRows)
private def box12133_4_gram161_run0 : Option (Grid 12) := box12133_4_gram161_run0Rows.map Grid.ofRows
private theorem box12133_4_gram161_run0_eq : (box12133_4_gram160_left.bind (run row12133Orientation.signs 18 0x51a454b8b5805183b03180315398b198b38481439381438181434381b498918481434381)) = box12133_4_gram161_run0 := by decide +kernel

private theorem box12133_4_gram161_run : box12133_4_gram160_left.bind (run row12133Orientation.signs 18 0x51a454b8b5805183b03180315398b198b38481439381438181434381b498918481434381) = box12133_4_gram161_run0 :=
  box12133_4_gram161_run0_eq

private def box12133_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram161_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram161_left : Option (Grid 12) := box12133_4_gram161_leftRows.map Grid.ofRows
private theorem box12133_4_gram161_left_eq : splitChild? row12133Orientation.signs box12133_4_gram161_run0 0 0 1 10 (88303735957384) false = box12133_4_gram161_left := by decide +kernel

private def box12133_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram161_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram161_right : Option (Grid 12) := box12133_4_gram161_rightRows.map Grid.ofRows
private theorem box12133_4_gram161_right_eq : splitChild? row12133Orientation.signs box12133_4_gram161_run0 0 0 1 10 (88303735957384) true = box12133_4_gram161_right := by decide +kernel

private def box12133_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram161_left.bind (run row12133Orientation.signs 14 0x91a4915454a1a95154b891855194518354a1b5815481538151a9a941))).map Grid.toRows)
private def box12133_4_gram162_run0 : Option (Grid 12) := box12133_4_gram162_run0Rows.map Grid.ofRows
private theorem box12133_4_gram162_run0_eq : (box12133_4_gram161_left.bind (run row12133Orientation.signs 14 0x91a4915454a1a95154b891855194518354a1b5815481538151a9a941)) = box12133_4_gram162_run0 := by decide +kernel

private theorem box12133_4_gram162_run : box12133_4_gram161_left.bind (run row12133Orientation.signs 14 0x91a4915454a1a95154b891855194518354a1b5815481538151a9a941) = box12133_4_gram162_run0 :=
  box12133_4_gram162_run0_eq

def box12133_4_gram162 : Tree 12 := .close 14 0x91a4915454a1a95154b891855194518354a1b5815481538151a9a941
private theorem box12133_4_gram162_checked : box12133_4_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram161_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram162_run (by decide +kernel)

private def box12133_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram161_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_4_gram163_run0 : Option (Grid 12) := box12133_4_gram163_run0Rows.map Grid.ofRows
private theorem box12133_4_gram163_run0_eq : (box12133_4_gram161_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_4_gram163_run0 := by decide +kernel

private theorem box12133_4_gram163_run : box12133_4_gram161_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_4_gram163_run0 :=
  box12133_4_gram163_run0_eq

def box12133_4_gram163 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_4_gram163_checked : box12133_4_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram163_run (by decide +kernel)

def box12133_4_gram161 : Tree 12 := .split 18 0x51a454b8b5805183b03180315398b198b38481439381438181434381b498918481434381 1 10 (88303735957384) box12133_4_gram162 box12133_4_gram163
private theorem box12133_4_gram161_checked : box12133_4_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram161_run box12133_4_gram161_left_eq box12133_4_gram161_right_eq box12133_4_gram162_checked box12133_4_gram163_checked

private def box12133_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram160_right.bind (run row12133Orientation.signs 13 0x403143b1b580b384b08443b1b384b1844031b498b19891844381))).map Grid.toRows)
private def box12133_4_gram164_run0 : Option (Grid 12) := box12133_4_gram164_run0Rows.map Grid.ofRows
private theorem box12133_4_gram164_run0_eq : (box12133_4_gram160_right.bind (run row12133Orientation.signs 13 0x403143b1b580b384b08443b1b384b1844031b498b19891844381)) = box12133_4_gram164_run0 := by decide +kernel

private theorem box12133_4_gram164_run : box12133_4_gram160_right.bind (run row12133Orientation.signs 13 0x403143b1b580b384b08443b1b384b1844031b498b19891844381) = box12133_4_gram164_run0 :=
  box12133_4_gram164_run0_eq

private def box12133_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram164_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram164_left : Option (Grid 12) := box12133_4_gram164_leftRows.map Grid.ofRows
private theorem box12133_4_gram164_left_eq : splitChild? row12133Orientation.signs box12133_4_gram164_run0 0 0 1 10 (88303735957384) false = box12133_4_gram164_left := by decide +kernel

private def box12133_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram164_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram164_right : Option (Grid 12) := box12133_4_gram164_rightRows.map Grid.ofRows
private theorem box12133_4_gram164_right_eq : splitChild? row12133Orientation.signs box12133_4_gram164_run0 0 0 1 10 (88303735957384) true = box12133_4_gram164_right := by decide +kernel

private theorem box12133_4_gram165_run : box12133_4_gram164_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram164_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram164_left

private def box12133_4_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram164_left 0 0 1 8 (182742926806589) false).map Grid.toRows)
private def box12133_4_gram165_left : Option (Grid 12) := box12133_4_gram165_leftRows.map Grid.ofRows
private theorem box12133_4_gram165_left_eq : splitChild? row12133Orientation.signs box12133_4_gram164_left 0 0 1 8 (182742926806589) false = box12133_4_gram165_left := by decide +kernel

private def box12133_4_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram164_left 0 0 1 8 (182742926806589) true).map Grid.toRows)
private def box12133_4_gram165_right : Option (Grid 12) := box12133_4_gram165_rightRows.map Grid.ofRows
private theorem box12133_4_gram165_right_eq : splitChild? row12133Orientation.signs box12133_4_gram164_left 0 0 1 8 (182742926806589) true = box12133_4_gram165_right := by decide +kernel

private def box12133_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram165_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031))).map Grid.toRows)
private def box12133_4_gram166_run0 : Option (Grid 12) := box12133_4_gram166_run0Rows.map Grid.ofRows
private theorem box12133_4_gram166_run0_eq : (box12133_4_gram165_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031)) = box12133_4_gram166_run0 := by decide +kernel

private theorem box12133_4_gram166_run : box12133_4_gram165_left.bind (run row12133Orientation.signs 9 0xb580b08451835398ba8493844381a8418031) = box12133_4_gram166_run0 :=
  box12133_4_gram166_run0_eq

private def box12133_4_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram166_run0 0 0 4 8 (78686902208478) false).map Grid.toRows)
private def box12133_4_gram166_left : Option (Grid 12) := box12133_4_gram166_leftRows.map Grid.ofRows
private theorem box12133_4_gram166_left_eq : splitChild? row12133Orientation.signs box12133_4_gram166_run0 0 0 4 8 (78686902208478) false = box12133_4_gram166_left := by decide +kernel

private def box12133_4_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram166_run0 0 0 4 8 (78686902208478) true).map Grid.toRows)
private def box12133_4_gram166_right : Option (Grid 12) := box12133_4_gram166_rightRows.map Grid.ofRows
private theorem box12133_4_gram166_right_eq : splitChild? row12133Orientation.signs box12133_4_gram166_run0 0 0 4 8 (78686902208478) true = box12133_4_gram166_right := by decide +kernel

private def box12133_4_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram166_left.bind (run row12133Orientation.signs 24 0x51a991b851b8b1a5ba85b1a451a45483518343b1b5a1ba41a941b580b4985398b198ba85b38493849184b0844381a841))).map Grid.toRows)
private def box12133_4_gram167_run0 : Option (Grid 12) := box12133_4_gram167_run0Rows.map Grid.ofRows
private theorem box12133_4_gram167_run0_eq : (box12133_4_gram166_left.bind (run row12133Orientation.signs 24 0x51a991b851b8b1a5ba85b1a451a45483518343b1b5a1ba41a941b580b4985398b198ba85b38493849184b0844381a841)) = box12133_4_gram167_run0 := by decide +kernel

private theorem box12133_4_gram167_run : box12133_4_gram166_left.bind (run row12133Orientation.signs 24 0x51a991b851b8b1a5ba85b1a451a45483518343b1b5a1ba41a941b580b4985398b198ba85b38493849184b0844381a841) = box12133_4_gram167_run0 :=
  box12133_4_gram167_run0_eq

def box12133_4_gram167 : Tree 12 := .close 24 0x51a991b851b8b1a5ba85b1a451a45483518343b1b5a1ba41a941b580b4985398b198ba85b38493849184b0844381a841
private theorem box12133_4_gram167_checked : box12133_4_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram167_run (by decide +kernel)

private def box12133_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram166_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_4_gram168_run0 : Option (Grid 12) := box12133_4_gram168_run0Rows.map Grid.ofRows
private theorem box12133_4_gram168_run0_eq : (box12133_4_gram166_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841)) = box12133_4_gram168_run0 := by decide +kernel

private theorem box12133_4_gram168_run : box12133_4_gram166_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841) = box12133_4_gram168_run0 :=
  box12133_4_gram168_run0_eq

def box12133_4_gram168 : Tree 12 := .close 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841
private theorem box12133_4_gram168_checked : box12133_4_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram168_run (by decide +kernel)

def box12133_4_gram166 : Tree 12 := .split 9 0xb580b08451835398ba8493844381a8418031 4 8 (78686902208478) box12133_4_gram167 box12133_4_gram168
private theorem box12133_4_gram166_checked : box12133_4_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram166_run box12133_4_gram166_left_eq box12133_4_gram166_right_eq box12133_4_gram167_checked box12133_4_gram168_checked

private def box12133_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram165_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1b58051a4b043ba41403154b8ba85ba9443b1a941b580b19851989184b0844083a8418031))).map Grid.toRows)
private def box12133_4_gram169_run0 : Option (Grid 12) := box12133_4_gram169_run0Rows.map Grid.ofRows
private theorem box12133_4_gram169_run0_eq : (box12133_4_gram165_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1b58051a4b043ba41403154b8ba85ba9443b1a941b580b19851989184b0844083a8418031)) = box12133_4_gram169_run0 := by decide +kernel

private theorem box12133_4_gram169_run : box12133_4_gram165_right.bind (run row12133Orientation.signs 22 0x108551a454b8b5a1b58051a4b043ba41403154b8ba85ba9443b1a941b580b19851989184b0844083a8418031) = box12133_4_gram169_run0 :=
  box12133_4_gram169_run0_eq

def box12133_4_gram169 : Tree 12 := .close 22 0x108551a454b8b5a1b58051a4b043ba41403154b8ba85ba9443b1a941b580b19851989184b0844083a8418031
private theorem box12133_4_gram169_checked : box12133_4_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram165_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram169_run (by decide +kernel)

def box12133_4_gram165 : Tree 12 := .split 0 0x0 1 8 (182742926806589) box12133_4_gram166 box12133_4_gram169
private theorem box12133_4_gram165_checked : box12133_4_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram164_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram165_run box12133_4_gram165_left_eq box12133_4_gram165_right_eq box12133_4_gram166_checked box12133_4_gram169_checked

private def box12133_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram164_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941))).map Grid.toRows)
private def box12133_4_gram170_run0 : Option (Grid 12) := box12133_4_gram170_run0Rows.map Grid.ofRows
private theorem box12133_4_gram170_run0_eq : (box12133_4_gram164_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941)) = box12133_4_gram170_run0 := by decide +kernel

private theorem box12133_4_gram170_run : box12133_4_gram164_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941) = box12133_4_gram170_run0 :=
  box12133_4_gram170_run0_eq

private def box12133_4_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram170_run0 0 0 1 8 (182742926806589) false).map Grid.toRows)
private def box12133_4_gram170_left : Option (Grid 12) := box12133_4_gram170_leftRows.map Grid.ofRows
private theorem box12133_4_gram170_left_eq : splitChild? row12133Orientation.signs box12133_4_gram170_run0 0 0 1 8 (182742926806589) false = box12133_4_gram170_left := by decide +kernel

private def box12133_4_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram170_run0 0 0 1 8 (182742926806589) true).map Grid.toRows)
private def box12133_4_gram170_right : Option (Grid 12) := box12133_4_gram170_rightRows.map Grid.ofRows
private theorem box12133_4_gram170_right_eq : splitChild? row12133Orientation.signs box12133_4_gram170_run0 0 0 1 8 (182742926806589) true = box12133_4_gram170_right := by decide +kernel

private def box12133_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram170_left.bind (run row12133Orientation.signs 24 0x51a454b8b5a151baba85b1a4a8b1ba41ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031))).map Grid.toRows)
private def box12133_4_gram171_run0 : Option (Grid 12) := box12133_4_gram171_run0Rows.map Grid.ofRows
private theorem box12133_4_gram171_run0_eq : (box12133_4_gram170_left.bind (run row12133Orientation.signs 24 0x51a454b8b5a151baba85b1a4a8b1ba41ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031)) = box12133_4_gram171_run0 := by decide +kernel

private theorem box12133_4_gram171_run : box12133_4_gram170_left.bind (run row12133Orientation.signs 24 0x51a454b8b5a151baba85b1a4a8b1ba41ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031) = box12133_4_gram171_run0 :=
  box12133_4_gram171_run0_eq

def box12133_4_gram171 : Tree 12 := .close 24 0x51a454b8b5a151baba85b1a4a8b1ba41ba85b1a4b580ba85b08451834031b5805398b1989384b08443814081a8418031
private theorem box12133_4_gram171_checked : box12133_4_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram170_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram171_run (by decide +kernel)

private def box12133_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram170_right.bind (run row12133Orientation.signs 31 0xba51ba41b58051ba51b8ba85a8b4b1a451a4b04343b1ba414031b58054b8ba85b1a4b384b04343b14031b580b198ba85b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_4_gram172_run0 : Option (Grid 12) := box12133_4_gram172_run0Rows.map Grid.ofRows
private theorem box12133_4_gram172_run0_eq : (box12133_4_gram170_right.bind (run row12133Orientation.signs 31 0xba51ba41b58051ba51b8ba85a8b4b1a451a4b04343b1ba414031b58054b8ba85b1a4b384b04343b14031b580b198ba85b3849184b08440834381a8418031)) = box12133_4_gram172_run0 := by decide +kernel

private theorem box12133_4_gram172_run : box12133_4_gram170_right.bind (run row12133Orientation.signs 31 0xba51ba41b58051ba51b8ba85a8b4b1a451a4b04343b1ba414031b58054b8ba85b1a4b384b04343b14031b580b198ba85b3849184b08440834381a8418031) = box12133_4_gram172_run0 :=
  box12133_4_gram172_run0_eq

def box12133_4_gram172 : Tree 12 := .close 31 0xba51ba41b58051ba51b8ba85a8b4b1a451a4b04343b1ba414031b58054b8ba85b1a4b384b04343b14031b580b198ba85b3849184b08440834381a8418031
private theorem box12133_4_gram172_checked : box12133_4_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram170_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram172_run (by decide +kernel)

def box12133_4_gram170 : Tree 12 := .split 3 0x51a4ba94a941 1 8 (182742926806589) box12133_4_gram171 box12133_4_gram172
private theorem box12133_4_gram170_checked : box12133_4_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram164_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram170_run box12133_4_gram170_left_eq box12133_4_gram170_right_eq box12133_4_gram171_checked box12133_4_gram172_checked

def box12133_4_gram164 : Tree 12 := .split 13 0x403143b1b580b384b08443b1b384b1844031b498b19891844381 1 10 (88303735957384) box12133_4_gram165 box12133_4_gram170
private theorem box12133_4_gram164_checked : box12133_4_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram164_run box12133_4_gram164_left_eq box12133_4_gram164_right_eq box12133_4_gram165_checked box12133_4_gram170_checked

def box12133_4_gram160 : Tree 12 := .split 2 0x84318031 4 8 (61383056090922) box12133_4_gram161 box12133_4_gram164
private theorem box12133_4_gram160_checked : box12133_4_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram160_run box12133_4_gram160_left_eq box12133_4_gram160_right_eq box12133_4_gram161_checked box12133_4_gram164_checked

def box12133_4_gram132 : Tree 12 := .split 0 0x0 1 8 (159850790940001) box12133_4_gram133 box12133_4_gram160
theorem box12133_4_gram132_checked : box12133_4_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram132_run box12133_4_gram132_left_eq box12133_4_gram132_right_eq box12133_4_gram133_checked box12133_4_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
