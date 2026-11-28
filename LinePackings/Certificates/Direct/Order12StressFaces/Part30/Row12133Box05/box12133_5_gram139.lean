module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_5_gram139_run : box12133_5_gram138_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram138_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram138_left

private def box12133_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram138_left 0 0 4 8 (57880218239892) false).map Grid.toRows)
private def box12133_5_gram139_left : Option (Grid 12) := box12133_5_gram139_leftRows.map Grid.ofRows
private theorem box12133_5_gram139_left_eq : splitChild? row12133Orientation.signs box12133_5_gram138_left 0 0 4 8 (57880218239892) false = box12133_5_gram139_left := by decide +kernel

private def box12133_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram138_left 0 0 4 8 (57880218239892) true).map Grid.toRows)
private def box12133_5_gram139_right : Option (Grid 12) := box12133_5_gram139_rightRows.map Grid.ofRows
private theorem box12133_5_gram139_right_eq : splitChild? row12133Orientation.signs box12133_5_gram138_left 0 0 4 8 (57880218239892) true = box12133_5_gram139_right := by decide +kernel

private def box12133_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram139_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_5_gram140_run0 : Option (Grid 12) := box12133_5_gram140_run0Rows.map Grid.ofRows
private theorem box12133_5_gram140_run0_eq : (box12133_5_gram139_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_5_gram140_run0 := by decide +kernel

private theorem box12133_5_gram140_run : box12133_5_gram139_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_5_gram140_run0 :=
  box12133_5_gram140_run0_eq

private def box12133_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram140_left : Option (Grid 12) := box12133_5_gram140_leftRows.map Grid.ofRows
private theorem box12133_5_gram140_left_eq : splitChild? row12133Orientation.signs box12133_5_gram140_run0 0 0 1 10 (89116408366095) false = box12133_5_gram140_left := by decide +kernel

private def box12133_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram140_right : Option (Grid 12) := box12133_5_gram140_rightRows.map Grid.ofRows
private theorem box12133_5_gram140_right_eq : splitChild? row12133Orientation.signs box12133_5_gram140_run0 0 0 1 10 (89116408366095) true = box12133_5_gram140_right := by decide +kernel

private theorem box12133_5_gram141_run : box12133_5_gram140_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram140_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram140_left

private def box12133_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_left 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram141_left : Option (Grid 12) := box12133_5_gram141_leftRows.map Grid.ofRows
private theorem box12133_5_gram141_left_eq : splitChild? row12133Orientation.signs box12133_5_gram140_left 0 0 1 8 (137568341385063) false = box12133_5_gram141_left := by decide +kernel

private def box12133_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_left 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram141_right : Option (Grid 12) := box12133_5_gram141_rightRows.map Grid.ofRows
private theorem box12133_5_gram141_right_eq : splitChild? row12133Orientation.signs box12133_5_gram140_left 0 0 1 8 (137568341385063) true = box12133_5_gram141_right := by decide +kernel

private def box12133_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram141_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_5_gram142_run0 : Option (Grid 12) := box12133_5_gram142_run0Rows.map Grid.ofRows
private theorem box12133_5_gram142_run0_eq : (box12133_5_gram141_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_5_gram142_run0 := by decide +kernel

private theorem box12133_5_gram142_run : box12133_5_gram141_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_5_gram142_run0 :=
  box12133_5_gram142_run0_eq

private def box12133_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram142_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram142_left : Option (Grid 12) := box12133_5_gram142_leftRows.map Grid.ofRows
private theorem box12133_5_gram142_left_eq : splitChild? row12133Orientation.signs box12133_5_gram142_run0 0 0 4 8 (38431886238789) false = box12133_5_gram142_left := by decide +kernel

private def box12133_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram142_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram142_right : Option (Grid 12) := box12133_5_gram142_rightRows.map Grid.ofRows
private theorem box12133_5_gram142_right_eq : splitChild? row12133Orientation.signs box12133_5_gram142_run0 0 0 4 8 (38431886238789) true = box12133_5_gram142_right := by decide +kernel

private def box12133_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram142_left.bind (run row12133Orientation.signs 19 0xba8551a4b58050a954b8b3989381a941a041b58051b8b498b198b0989384918490844081a841))).map Grid.toRows)
private def box12133_5_gram143_run0 : Option (Grid 12) := box12133_5_gram143_run0Rows.map Grid.ofRows
private theorem box12133_5_gram143_run0_eq : (box12133_5_gram142_left.bind (run row12133Orientation.signs 19 0xba8551a4b58050a954b8b3989381a941a041b58051b8b498b198b0989384918490844081a841)) = box12133_5_gram143_run0 := by decide +kernel

private theorem box12133_5_gram143_run : box12133_5_gram142_left.bind (run row12133Orientation.signs 19 0xba8551a4b58050a954b8b3989381a941a041b58051b8b498b198b0989384918490844081a841) = box12133_5_gram143_run0 :=
  box12133_5_gram143_run0_eq

private def box12133_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram143_run0 0 0 1 10 (77427599344693) false).map Grid.toRows)
private def box12133_5_gram143_left : Option (Grid 12) := box12133_5_gram143_leftRows.map Grid.ofRows
private theorem box12133_5_gram143_left_eq : splitChild? row12133Orientation.signs box12133_5_gram143_run0 0 0 1 10 (77427599344693) false = box12133_5_gram143_left := by decide +kernel

private def box12133_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram143_run0 0 0 1 10 (77427599344693) true).map Grid.toRows)
private def box12133_5_gram143_right : Option (Grid 12) := box12133_5_gram143_rightRows.map Grid.ofRows
private theorem box12133_5_gram143_right_eq : splitChild? row12133Orientation.signs box12133_5_gram143_run0 0 0 1 10 (77427599344693) true = box12133_5_gram143_right := by decide +kernel

private def box12133_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram143_left.bind (run row12133Orientation.signs 29 0x3240421042a5213054b8ba85b5a13240421042a5ba85b5a1213054b8ba85b5a13240421042a554b8ba85b5a151a982a5ba85b5a1ba81a941a841))).map Grid.toRows)
private def box12133_5_gram144_run0 : Option (Grid 12) := box12133_5_gram144_run0Rows.map Grid.ofRows
private theorem box12133_5_gram144_run0_eq : (box12133_5_gram143_left.bind (run row12133Orientation.signs 29 0x3240421042a5213054b8ba85b5a13240421042a5ba85b5a1213054b8ba85b5a13240421042a554b8ba85b5a151a982a5ba85b5a1ba81a941a841)) = box12133_5_gram144_run0 := by decide +kernel

private theorem box12133_5_gram144_run : box12133_5_gram143_left.bind (run row12133Orientation.signs 29 0x3240421042a5213054b8ba85b5a13240421042a5ba85b5a1213054b8ba85b5a13240421042a554b8ba85b5a151a982a5ba85b5a1ba81a941a841) = box12133_5_gram144_run0 :=
  box12133_5_gram144_run0_eq

private def box12133_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram144_run0 0 0 1 8 (126162315185888) false).map Grid.toRows)
private def box12133_5_gram144_left : Option (Grid 12) := box12133_5_gram144_leftRows.map Grid.ofRows
private theorem box12133_5_gram144_left_eq : splitChild? row12133Orientation.signs box12133_5_gram144_run0 0 0 1 8 (126162315185888) false = box12133_5_gram144_left := by decide +kernel

private def box12133_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram144_run0 0 0 1 8 (126162315185888) true).map Grid.toRows)
private def box12133_5_gram144_right : Option (Grid 12) := box12133_5_gram144_rightRows.map Grid.ofRows
private theorem box12133_5_gram144_right_eq : splitChild? row12133Orientation.signs box12133_5_gram144_run0 0 0 1 8 (126162315185888) true = box12133_5_gram144_right := by decide +kernel

private def box12133_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram144_left.bind (run row12133Orientation.signs 22 0xb321b1802130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a251a84180318240))).map Grid.toRows)
private def box12133_5_gram145_run0 : Option (Grid 12) := box12133_5_gram145_run0Rows.map Grid.ofRows
private theorem box12133_5_gram145_run0_eq : (box12133_5_gram144_left.bind (run row12133Orientation.signs 22 0xb321b1802130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a251a84180318240)) = box12133_5_gram145_run0 := by decide +kernel

private theorem box12133_5_gram145_run : box12133_5_gram144_left.bind (run row12133Orientation.signs 22 0xb321b1802130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a251a84180318240) = box12133_5_gram145_run0 :=
  box12133_5_gram145_run0_eq

def box12133_5_gram145 : Tree 12 := .close 22 0xb321b1802130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a251a84180318240
private theorem box12133_5_gram145_checked : box12133_5_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram144_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram145_run (by decide +kernel)

private def box12133_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram144_right.bind (run row12133Orientation.signs 14 0xb09890a550b2b052b5a1b2a150a1ba81a0819081a251a84180312130))).map Grid.toRows)
private def box12133_5_gram146_run0 : Option (Grid 12) := box12133_5_gram146_run0Rows.map Grid.ofRows
private theorem box12133_5_gram146_run0_eq : (box12133_5_gram144_right.bind (run row12133Orientation.signs 14 0xb09890a550b2b052b5a1b2a150a1ba81a0819081a251a84180312130)) = box12133_5_gram146_run0 := by decide +kernel

private theorem box12133_5_gram146_run : box12133_5_gram144_right.bind (run row12133Orientation.signs 14 0xb09890a550b2b052b5a1b2a150a1ba81a0819081a251a84180312130) = box12133_5_gram146_run0 :=
  box12133_5_gram146_run0_eq

def box12133_5_gram146 : Tree 12 := .close 14 0xb09890a550b2b052b5a1b2a150a1ba81a0819081a251a84180312130
private theorem box12133_5_gram146_checked : box12133_5_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram144_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram146_run (by decide +kernel)

def box12133_5_gram144 : Tree 12 := .split 29 0x3240421042a5213054b8ba85b5a13240421042a5ba85b5a1213054b8ba85b5a13240421042a554b8ba85b5a151a982a5ba85b5a1ba81a941a841 1 8 (126162315185888) box12133_5_gram145 box12133_5_gram146
private theorem box12133_5_gram144_checked : box12133_5_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram143_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram144_run box12133_5_gram144_left_eq box12133_5_gram144_right_eq box12133_5_gram145_checked box12133_5_gram146_checked

private def box12133_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram143_right.bind (run row12133Orientation.signs 32 0xb052b5a1ba41b231b180b1302130321021bab098a285b052b5a1b2a1824050a990b842a5a095ba85b052b5a1b2a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041))).map Grid.toRows)
private def box12133_5_gram147_run0 : Option (Grid 12) := box12133_5_gram147_run0Rows.map Grid.ofRows
private theorem box12133_5_gram147_run0_eq : (box12133_5_gram143_right.bind (run row12133Orientation.signs 32 0xb052b5a1ba41b231b180b1302130321021bab098a285b052b5a1b2a1824050a990b842a5a095ba85b052b5a1b2a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041)) = box12133_5_gram147_run0 := by decide +kernel

private def box12133_5_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram147_run0.bind (run row12133Orientation.signs 3 0xb052b5a1ba41))).map Grid.toRows)
private def box12133_5_gram147_run32 : Option (Grid 12) := box12133_5_gram147_run32Rows.map Grid.ofRows
private theorem box12133_5_gram147_run32_eq : (box12133_5_gram147_run0.bind (run row12133Orientation.signs 3 0xb052b5a1ba41)) = box12133_5_gram147_run32 := by decide +kernel

private theorem box12133_5_gram147_run : box12133_5_gram143_right.bind (run row12133Orientation.signs 35 0xb052b5a1ba41b231b180b1302130321021bab098a285b052b5a1b2a1824050a990b842a5a095ba85b052b5a1b2a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041) = box12133_5_gram147_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb052b5a1ba41b231b180b1302130321021bab098a285b052b5a1b2a1824050a990b842a5a095ba85b052b5a1b2a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041 box12133_5_gram147_run0_eq (box12133_5_gram147_run32_eq)

def box12133_5_gram147 : Tree 12 := .close 35 0xb052b5a1ba41b231b180b1302130321021bab098a285b052b5a1b2a1824050a990b842a5a095ba85b052b5a1b2a1a251425151a950a954b8ba85b5a154a1ba81a941a841a041
private theorem box12133_5_gram147_checked : box12133_5_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram147_run (by decide +kernel)

def box12133_5_gram143 : Tree 12 := .split 19 0xba8551a4b58050a954b8b3989381a941a041b58051b8b498b198b0989384918490844081a841 1 10 (77427599344693) box12133_5_gram144 box12133_5_gram147
private theorem box12133_5_gram143_checked : box12133_5_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram142_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram143_run box12133_5_gram143_left_eq box12133_5_gram143_right_eq box12133_5_gram144_checked box12133_5_gram147_checked

private def box12133_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram142_right.bind (run row12133Orientation.signs 31 0xb062b2a1a2512130ba8551a460b3ba41b580a840324054b842a5b0845183a041b580421054b8b4985398b198b098938491849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_5_gram148_run0 : Option (Grid 12) := box12133_5_gram148_run0Rows.map Grid.ofRows
private theorem box12133_5_gram148_run0_eq : (box12133_5_gram142_right.bind (run row12133Orientation.signs 31 0xb062b2a1a2512130ba8551a460b3ba41b580a840324054b842a5b0845183a041b580421054b8b4985398b198b098938491849084ba814381a0814081a841)) = box12133_5_gram148_run0 := by decide +kernel

private theorem box12133_5_gram148_run : box12133_5_gram142_right.bind (run row12133Orientation.signs 31 0xb062b2a1a2512130ba8551a460b3ba41b580a840324054b842a5b0845183a041b580421054b8b4985398b198b098938491849084ba814381a0814081a841) = box12133_5_gram148_run0 :=
  box12133_5_gram148_run0_eq

def box12133_5_gram148 : Tree 12 := .close 31 0xb062b2a1a2512130ba8551a460b3ba41b580a840324054b842a5b0845183a041b580421054b8b4985398b198b098938491849084ba814381a0814081a841
private theorem box12133_5_gram148_checked : box12133_5_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram142_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram148_run (by decide +kernel)

def box12133_5_gram142 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (38431886238789) box12133_5_gram143 box12133_5_gram148
private theorem box12133_5_gram142_checked : box12133_5_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram141_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram142_run box12133_5_gram142_left_eq box12133_5_gram142_right_eq box12133_5_gram143_checked box12133_5_gram148_checked

private def box12133_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram141_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_5_gram149_run0 : Option (Grid 12) := box12133_5_gram149_run0Rows.map Grid.ofRows
private theorem box12133_5_gram149_run0_eq : (box12133_5_gram141_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031)) = box12133_5_gram149_run0 := by decide +kernel

private theorem box12133_5_gram149_run : box12133_5_gram141_right.bind (run row12133Orientation.signs 10 0xb580b098938190819031b1989384918443818031) = box12133_5_gram149_run0 :=
  box12133_5_gram149_run0_eq

private def box12133_5_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram149_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram149_left : Option (Grid 12) := box12133_5_gram149_leftRows.map Grid.ofRows
private theorem box12133_5_gram149_left_eq : splitChild? row12133Orientation.signs box12133_5_gram149_run0 0 0 4 8 (38431886238789) false = box12133_5_gram149_left := by decide +kernel

private def box12133_5_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram149_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram149_right : Option (Grid 12) := box12133_5_gram149_rightRows.map Grid.ofRows
private theorem box12133_5_gram149_right_eq : splitChild? row12133Orientation.signs box12133_5_gram149_run0 0 0 4 8 (38431886238789) true = box12133_5_gram149_right := by decide +kernel

private def box12133_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram149_left.bind (run row12133Orientation.signs 32 0xb052b2a1b581ba51a251b58051a950a9b0985098a095ba8551a454835183ba419031b58050a953985098b4819381a941a04190314031b19893849184ba8143814081a841))).map Grid.toRows)
private def box12133_5_gram150_run0 : Option (Grid 12) := box12133_5_gram150_run0Rows.map Grid.ofRows
private theorem box12133_5_gram150_run0_eq : (box12133_5_gram149_left.bind (run row12133Orientation.signs 32 0xb052b2a1b581ba51a251b58051a950a9b0985098a095ba8551a454835183ba419031b58050a953985098b4819381a941a04190314031b19893849184ba8143814081a841)) = box12133_5_gram150_run0 := by decide +kernel

private def box12133_5_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram150_run0.bind (run row12133Orientation.signs 2 0xb052b2a1))).map Grid.toRows)
private def box12133_5_gram150_run32 : Option (Grid 12) := box12133_5_gram150_run32Rows.map Grid.ofRows
private theorem box12133_5_gram150_run32_eq : (box12133_5_gram150_run0.bind (run row12133Orientation.signs 2 0xb052b2a1)) = box12133_5_gram150_run32 := by decide +kernel

private theorem box12133_5_gram150_run : box12133_5_gram149_left.bind (run row12133Orientation.signs 34 0xb052b2a1b581ba51a251b58051a950a9b0985098a095ba8551a454835183ba419031b58050a953985098b4819381a941a04190314031b19893849184ba8143814081a841) = box12133_5_gram150_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb052b2a1b581ba51a251b58051a950a9b0985098a095ba8551a454835183ba419031b58050a953985098b4819381a941a04190314031b19893849184ba8143814081a841 box12133_5_gram150_run0_eq (box12133_5_gram150_run32_eq)

def box12133_5_gram150 : Tree 12 := .close 34 0xb052b2a1b581ba51a251b58051a950a9b0985098a095ba8551a454835183ba419031b58050a953985098b4819381a941a04190314031b19893849184ba8143814081a841
private theorem box12133_5_gram150_checked : box12133_5_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram149_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram150_run (by decide +kernel)

private def box12133_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram149_right.bind (run row12133Orientation.signs 27 0x21a442b342512130321021baba85b5a154a1b2a1a251ba4151a942a5ba8551a4b384b1845183a94154b8b49853989384ba814381a841))).map Grid.toRows)
private def box12133_5_gram151_run0 : Option (Grid 12) := box12133_5_gram151_run0Rows.map Grid.ofRows
private theorem box12133_5_gram151_run0_eq : (box12133_5_gram149_right.bind (run row12133Orientation.signs 27 0x21a442b342512130321021baba85b5a154a1b2a1a251ba4151a942a5ba8551a4b384b1845183a94154b8b49853989384ba814381a841)) = box12133_5_gram151_run0 := by decide +kernel

private theorem box12133_5_gram151_run : box12133_5_gram149_right.bind (run row12133Orientation.signs 27 0x21a442b342512130321021baba85b5a154a1b2a1a251ba4151a942a5ba8551a4b384b1845183a94154b8b49853989384ba814381a841) = box12133_5_gram151_run0 :=
  box12133_5_gram151_run0_eq

def box12133_5_gram151 : Tree 12 := .close 27 0x21a442b342512130321021baba85b5a154a1b2a1a251ba4151a942a5ba8551a4b384b1845183a94154b8b49853989384ba814381a841
private theorem box12133_5_gram151_checked : box12133_5_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram149_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram151_run (by decide +kernel)

def box12133_5_gram149 : Tree 12 := .split 10 0xb580b098938190819031b1989384918443818031 4 8 (38431886238789) box12133_5_gram150 box12133_5_gram151
private theorem box12133_5_gram149_checked : box12133_5_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram141_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram149_run box12133_5_gram149_left_eq box12133_5_gram149_right_eq box12133_5_gram150_checked box12133_5_gram151_checked

def box12133_5_gram141 : Tree 12 := .split 0 0x0 1 8 (137568341385063) box12133_5_gram142 box12133_5_gram149
private theorem box12133_5_gram141_checked : box12133_5_gram141.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram140_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram141_run box12133_5_gram141_left_eq box12133_5_gram141_right_eq box12133_5_gram142_checked box12133_5_gram149_checked

private theorem box12133_5_gram152_run : box12133_5_gram140_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram140_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram140_right

private def box12133_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_right 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram152_left : Option (Grid 12) := box12133_5_gram152_leftRows.map Grid.ofRows
private theorem box12133_5_gram152_left_eq : splitChild? row12133Orientation.signs box12133_5_gram140_right 0 0 1 8 (137568341385063) false = box12133_5_gram152_left := by decide +kernel

private def box12133_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram140_right 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram152_right : Option (Grid 12) := box12133_5_gram152_rightRows.map Grid.ofRows
private theorem box12133_5_gram152_right_eq : splitChild? row12133Orientation.signs box12133_5_gram140_right 0 0 1 8 (137568341385063) true = box12133_5_gram152_right := by decide +kernel

private def box12133_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram152_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_5_gram153_run0 : Option (Grid 12) := box12133_5_gram153_run0Rows.map Grid.ofRows
private theorem box12133_5_gram153_run0_eq : (box12133_5_gram152_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_5_gram153_run0 := by decide +kernel

private theorem box12133_5_gram153_run : box12133_5_gram152_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_5_gram153_run0 :=
  box12133_5_gram153_run0_eq

private def box12133_5_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram153_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram153_left : Option (Grid 12) := box12133_5_gram153_leftRows.map Grid.ofRows
private theorem box12133_5_gram153_left_eq : splitChild? row12133Orientation.signs box12133_5_gram153_run0 0 0 4 8 (38431886238789) false = box12133_5_gram153_left := by decide +kernel

private def box12133_5_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram153_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram153_right : Option (Grid 12) := box12133_5_gram153_rightRows.map Grid.ofRows
private theorem box12133_5_gram153_right_eq : splitChild? row12133Orientation.signs box12133_5_gram153_run0 0 0 4 8 (38431886238789) true = box12133_5_gram153_right := by decide +kernel

private def box12133_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram153_left.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a251213050a954b8ba8551a4b581a051324054b842a551a4b58050a954b850a1b58151a9b39851a4ba81a941a041421054b851b8b498b198b0989384918490844081a841))).map Grid.toRows)
private def box12133_5_gram154_run0 : Option (Grid 12) := box12133_5_gram154_run0Rows.map Grid.ofRows
private theorem box12133_5_gram154_run0_eq : (box12133_5_gram153_left.bind (run row12133Orientation.signs 32 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a251213050a954b8ba8551a4b581a051324054b842a551a4b58050a954b850a1b58151a9b39851a4ba81a941a041421054b851b8b498b198b0989384918490844081a841)) = box12133_5_gram154_run0 := by decide +kernel

private def box12133_5_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram154_run0.bind (run row12133Orientation.signs 13 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a2512130))).map Grid.toRows)
private def box12133_5_gram154_run32 : Option (Grid 12) := box12133_5_gram154_run32Rows.map Grid.ofRows
private theorem box12133_5_gram154_run32_eq : (box12133_5_gram154_run0.bind (run row12133Orientation.signs 13 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a2512130)) = box12133_5_gram154_run32 := by decide +kernel

private theorem box12133_5_gram154_run : box12133_5_gram153_left.bind (run row12133Orientation.signs 45 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a251213050a954b8ba8551a4b581a051324054b842a551a4b58050a954b850a1b58151a9b39851a4ba81a941a041421054b851b8b498b198b0989384918490844081a841) = box12133_5_gram154_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a251213050a954b8ba8551a4b581a051324054b842a551a4b58050a954b850a1b58151a9b39851a4ba81a941a041421054b851b8b498b198b0989384918490844081a841 box12133_5_gram154_run0_eq (box12133_5_gram154_run32_eq)

def box12133_5_gram154 : Tree 12 := .close 45 0xb052b2a1b5815081b031b180b13051a4b052b2a1b581a251213050a954b8ba8551a4b581a051324054b842a551a4b58050a954b850a1b58151a9b39851a4ba81a941a041421054b851b8b498b198b0989384918490844081a841
private theorem box12133_5_gram154_checked : box12133_5_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram153_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram154_run (by decide +kernel)

private def box12133_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram153_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841))).map Grid.toRows)
private def box12133_5_gram155_run0 : Option (Grid 12) := box12133_5_gram155_run0Rows.map Grid.ofRows
private theorem box12133_5_gram155_run0_eq : (box12133_5_gram153_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841)) = box12133_5_gram155_run0 := by decide +kernel

private theorem box12133_5_gram155_run : box12133_5_gram153_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841) = box12133_5_gram155_run0 :=
  box12133_5_gram155_run0_eq

def box12133_5_gram155 : Tree 12 := .close 24 0xb3212130321021baba85b5a1b2a1a251ba4151a9ba8551a4b384b1845183a94154b8b498539893849184ba814381a841
private theorem box12133_5_gram155_checked : box12133_5_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram153_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram155_run (by decide +kernel)

def box12133_5_gram153 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (38431886238789) box12133_5_gram154 box12133_5_gram155
private theorem box12133_5_gram153_checked : box12133_5_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram152_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram153_run box12133_5_gram153_left_eq box12133_5_gram153_right_eq box12133_5_gram154_checked box12133_5_gram155_checked

private def box12133_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram152_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031))).map Grid.toRows)
private def box12133_5_gram156_run0 : Option (Grid 12) := box12133_5_gram156_run0Rows.map Grid.ofRows
private theorem box12133_5_gram156_run0_eq : (box12133_5_gram152_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031)) = box12133_5_gram156_run0 := by decide +kernel

private theorem box12133_5_gram156_run : box12133_5_gram152_right.bind (run row12133Orientation.signs 11 0xb5805398b098938190819031b1989384918443818031) = box12133_5_gram156_run0 :=
  box12133_5_gram156_run0_eq

private def box12133_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram156_run0 0 0 4 8 (38431886238789) false).map Grid.toRows)
private def box12133_5_gram156_left : Option (Grid 12) := box12133_5_gram156_leftRows.map Grid.ofRows
private theorem box12133_5_gram156_left_eq : splitChild? row12133Orientation.signs box12133_5_gram156_run0 0 0 4 8 (38431886238789) false = box12133_5_gram156_left := by decide +kernel

private def box12133_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram156_run0 0 0 4 8 (38431886238789) true).map Grid.toRows)
private def box12133_5_gram156_right : Option (Grid 12) := box12133_5_gram156_rightRows.map Grid.ofRows
private theorem box12133_5_gram156_right_eq : splitChild? row12133Orientation.signs box12133_5_gram156_run0 0 0 4 8 (38431886238789) true = box12133_5_gram156_right := by decide +kernel

private def box12133_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram156_left.bind (run row12133Orientation.signs 7 0x805151a9a94151a4918454834381))).map Grid.toRows)
private def box12133_5_gram157_run0 : Option (Grid 12) := box12133_5_gram157_run0Rows.map Grid.ofRows
private theorem box12133_5_gram157_run0_eq : (box12133_5_gram156_left.bind (run row12133Orientation.signs 7 0x805151a9a94151a4918454834381)) = box12133_5_gram157_run0 := by decide +kernel

private theorem box12133_5_gram157_run : box12133_5_gram156_left.bind (run row12133Orientation.signs 7 0x805151a9a94151a4918454834381) = box12133_5_gram157_run0 :=
  box12133_5_gram157_run0_eq

def box12133_5_gram157 : Tree 12 := .close 7 0x805151a9a94151a4918454834381
private theorem box12133_5_gram157_checked : box12133_5_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram156_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram157_run (by decide +kernel)

private def box12133_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram156_right.bind (run row12133Orientation.signs 32 0xb0a5a095ba8550b4b584b084508440b3b052b5a154a1b2a150a1a251a051ba4151a954b8ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_5_gram158_run0 : Option (Grid 12) := box12133_5_gram158_run0Rows.map Grid.ofRows
private theorem box12133_5_gram158_run0_eq : (box12133_5_gram156_right.bind (run row12133Orientation.signs 32 0xb0a5a095ba8550b4b584b084508440b3b052b5a154a1b2a150a1a251a051ba4151a954b8ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841)) = box12133_5_gram158_run0 := by decide +kernel

private def box12133_5_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram158_run0.bind (run row12133Orientation.signs 6 0xb0a5a095ba8550b4b584b084))).map Grid.toRows)
private def box12133_5_gram158_run32 : Option (Grid 12) := box12133_5_gram158_run32Rows.map Grid.ofRows
private theorem box12133_5_gram158_run32_eq : (box12133_5_gram158_run0.bind (run row12133Orientation.signs 6 0xb0a5a095ba8550b4b584b084)) = box12133_5_gram158_run32 := by decide +kernel

private theorem box12133_5_gram158_run : box12133_5_gram156_right.bind (run row12133Orientation.signs 38 0xb0a5a095ba8550b4b584b084508440b3b052b5a154a1b2a150a1a251a051ba4151a954b8ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841) = box12133_5_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb0a5a095ba8550b4b584b084508440b3b052b5a154a1b2a150a1a251a051ba4151a954b8ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841 box12133_5_gram158_run0_eq (box12133_5_gram158_run32_eq)

def box12133_5_gram158 : Tree 12 := .close 38 0xb0a5a095ba8550b4b584b084508440b3b052b5a154a1b2a150a1a251a051ba4151a954b8ba8551a4b384b1845183a941a041b58054b8b4985398b0985098938491849084ba8143814081a841
private theorem box12133_5_gram158_checked : box12133_5_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram158_run (by decide +kernel)

def box12133_5_gram156 : Tree 12 := .split 11 0xb5805398b098938190819031b1989384918443818031 4 8 (38431886238789) box12133_5_gram157 box12133_5_gram158
private theorem box12133_5_gram156_checked : box12133_5_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram152_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram156_run box12133_5_gram156_left_eq box12133_5_gram156_right_eq box12133_5_gram157_checked box12133_5_gram158_checked

def box12133_5_gram152 : Tree 12 := .split 0 0x0 1 8 (137568341385063) box12133_5_gram153 box12133_5_gram156
private theorem box12133_5_gram152_checked : box12133_5_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram140_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram152_run box12133_5_gram152_left_eq box12133_5_gram152_right_eq box12133_5_gram153_checked box12133_5_gram156_checked

def box12133_5_gram140 : Tree 12 := .split 1 0x9184 1 10 (89116408366095) box12133_5_gram141 box12133_5_gram152
private theorem box12133_5_gram140_checked : box12133_5_gram140.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram140_run box12133_5_gram140_left_eq box12133_5_gram140_right_eq box12133_5_gram141_checked box12133_5_gram152_checked

private def box12133_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram139_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_5_gram159_run0 : Option (Grid 12) := box12133_5_gram159_run0Rows.map Grid.ofRows
private theorem box12133_5_gram159_run0_eq : (box12133_5_gram139_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_5_gram159_run0 := by decide +kernel

private theorem box12133_5_gram159_run : box12133_5_gram139_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_5_gram159_run0 :=
  box12133_5_gram159_run0_eq

private def box12133_5_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram159_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram159_left : Option (Grid 12) := box12133_5_gram159_leftRows.map Grid.ofRows
private theorem box12133_5_gram159_left_eq : splitChild? row12133Orientation.signs box12133_5_gram159_run0 0 0 1 10 (89116408366095) false = box12133_5_gram159_left := by decide +kernel

private def box12133_5_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram159_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram159_right : Option (Grid 12) := box12133_5_gram159_rightRows.map Grid.ofRows
private theorem box12133_5_gram159_right_eq : splitChild? row12133Orientation.signs box12133_5_gram159_run0 0 0 1 10 (89116408366095) true = box12133_5_gram159_right := by decide +kernel

private def box12133_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram159_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_5_gram160_run0 : Option (Grid 12) := box12133_5_gram160_run0Rows.map Grid.ofRows
private theorem box12133_5_gram160_run0_eq : (box12133_5_gram159_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_5_gram160_run0 := by decide +kernel

private theorem box12133_5_gram160_run : box12133_5_gram159_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_5_gram160_run0 :=
  box12133_5_gram160_run0_eq

private def box12133_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram160_run0 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram160_left : Option (Grid 12) := box12133_5_gram160_leftRows.map Grid.ofRows
private theorem box12133_5_gram160_left_eq : splitChild? row12133Orientation.signs box12133_5_gram160_run0 0 0 1 8 (137568341385063) false = box12133_5_gram160_left := by decide +kernel

private def box12133_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram160_run0 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram160_right : Option (Grid 12) := box12133_5_gram160_rightRows.map Grid.ofRows
private theorem box12133_5_gram160_right_eq : splitChild? row12133Orientation.signs box12133_5_gram160_run0 0 0 1 8 (137568341385063) true = box12133_5_gram160_right := by decide +kernel

private def box12133_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram160_left.bind (run row12133Orientation.signs 32 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1518051a454b8b5a151a454b8b5a15198ba8551a49580a84054b85098908460b3ba71ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_5_gram161_run0 : Option (Grid 12) := box12133_5_gram161_run0Rows.map Grid.ofRows
private theorem box12133_5_gram161_run0_eq : (box12133_5_gram160_left.bind (run row12133Orientation.signs 32 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1518051a454b8b5a151a454b8b5a15198ba8551a49580a84054b85098908460b3ba71ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031)) = box12133_5_gram161_run0 := by decide +kernel

private def box12133_5_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram161_run0.bind (run row12133Orientation.signs 18 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1))).map Grid.toRows)
private def box12133_5_gram161_run32 : Option (Grid 12) := box12133_5_gram161_run32Rows.map Grid.ofRows
private theorem box12133_5_gram161_run32_eq : (box12133_5_gram161_run0.bind (run row12133Orientation.signs 18 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1)) = box12133_5_gram161_run32 := by decide +kernel

private theorem box12133_5_gram161_run : box12133_5_gram160_left.bind (run row12133Orientation.signs 50 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1518051a454b8b5a151a454b8b5a15198ba8551a49580a84054b85098908460b3ba71ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031) = box12133_5_gram161_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1518051a454b8b5a151a454b8b5a15198ba8551a49580a84054b85098908460b3ba71ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031 box12133_5_gram161_run0_eq (box12133_5_gram161_run32_eq)

private def box12133_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram161_run32 0 0 4 8 (77328550240995) false).map Grid.toRows)
private def box12133_5_gram161_left : Option (Grid 12) := box12133_5_gram161_leftRows.map Grid.ofRows
private theorem box12133_5_gram161_left_eq : splitChild? row12133Orientation.signs box12133_5_gram161_run32 0 0 4 8 (77328550240995) false = box12133_5_gram161_left := by decide +kernel

private def box12133_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram161_run32 0 0 4 8 (77328550240995) true).map Grid.toRows)
private def box12133_5_gram161_right : Option (Grid 12) := box12133_5_gram161_rightRows.map Grid.ofRows
private theorem box12133_5_gram161_right_eq : splitChild? row12133Orientation.signs box12133_5_gram161_run32 0 0 4 8 (77328550240995) true = box12133_5_gram161_right := by decide +kernel

private def box12133_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram161_left.bind (run row12133Orientation.signs 13 0xb3212130b120321021b772b6b384b184b062b7a1b2a1a2512130))).map Grid.toRows)
private def box12133_5_gram162_run0 : Option (Grid 12) := box12133_5_gram162_run0Rows.map Grid.ofRows
private theorem box12133_5_gram162_run0_eq : (box12133_5_gram161_left.bind (run row12133Orientation.signs 13 0xb3212130b120321021b772b6b384b184b062b7a1b2a1a2512130)) = box12133_5_gram162_run0 := by decide +kernel

private theorem box12133_5_gram162_run : box12133_5_gram161_left.bind (run row12133Orientation.signs 13 0xb3212130b120321021b772b6b384b184b062b7a1b2a1a2512130) = box12133_5_gram162_run0 :=
  box12133_5_gram162_run0_eq

def box12133_5_gram162 : Tree 12 := .close 13 0xb3212130b120321021b772b6b384b184b062b7a1b2a1a2512130
private theorem box12133_5_gram162_checked : box12133_5_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram161_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram162_run (by decide +kernel)

private def box12133_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram161_right.bind (run row12133Orientation.signs 15 0xb120b210b19821b772b6b1849184b084b243b062b7a1b2a1a25132402130))).map Grid.toRows)
private def box12133_5_gram163_run0 : Option (Grid 12) := box12133_5_gram163_run0Rows.map Grid.ofRows
private theorem box12133_5_gram163_run0_eq : (box12133_5_gram161_right.bind (run row12133Orientation.signs 15 0xb120b210b19821b772b6b1849184b084b243b062b7a1b2a1a25132402130)) = box12133_5_gram163_run0 := by decide +kernel

private theorem box12133_5_gram163_run : box12133_5_gram161_right.bind (run row12133Orientation.signs 15 0xb120b210b19821b772b6b1849184b084b243b062b7a1b2a1a25132402130) = box12133_5_gram163_run0 :=
  box12133_5_gram163_run0_eq

def box12133_5_gram163 : Tree 12 := .close 15 0xb120b210b19821b772b6b1849184b084b243b062b7a1b2a1a25132402130
private theorem box12133_5_gram163_checked : box12133_5_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram163_run (by decide +kernel)

def box12133_5_gram161 : Tree 12 := .split 50 0x42a5ba8551a4324054b8b59842a5b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1518051a454b8b5a151a454b8b5a15198ba8551a49580a84054b85098908460b3ba71ba41a041b731b5804210b19890b4ba84b3849184b08443814081a8418031 4 8 (77328550240995) box12133_5_gram162 box12133_5_gram163
private theorem box12133_5_gram161_checked : box12133_5_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram161_run box12133_5_gram161_left_eq box12133_5_gram161_right_eq box12133_5_gram162_checked box12133_5_gram163_checked

private def box12133_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram160_right.bind (run row12133Orientation.signs 10 0x5183b5805398ba849384b08443814081a8418031))).map Grid.toRows)
private def box12133_5_gram164_run0 : Option (Grid 12) := box12133_5_gram164_run0Rows.map Grid.ofRows
private theorem box12133_5_gram164_run0_eq : (box12133_5_gram160_right.bind (run row12133Orientation.signs 10 0x5183b5805398ba849384b08443814081a8418031)) = box12133_5_gram164_run0 := by decide +kernel

private theorem box12133_5_gram164_run : box12133_5_gram160_right.bind (run row12133Orientation.signs 10 0x5183b5805398ba849384b08443814081a8418031) = box12133_5_gram164_run0 :=
  box12133_5_gram164_run0_eq

private def box12133_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram164_run0 0 0 4 8 (77328550240995) false).map Grid.toRows)
private def box12133_5_gram164_left : Option (Grid 12) := box12133_5_gram164_leftRows.map Grid.ofRows
private theorem box12133_5_gram164_left_eq : splitChild? row12133Orientation.signs box12133_5_gram164_run0 0 0 4 8 (77328550240995) false = box12133_5_gram164_left := by decide +kernel

private def box12133_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram164_run0 0 0 4 8 (77328550240995) true).map Grid.toRows)
private def box12133_5_gram164_right : Option (Grid 12) := box12133_5_gram164_rightRows.map Grid.ofRows
private theorem box12133_5_gram164_right_eq : splitChild? row12133Orientation.signs box12133_5_gram164_run0 0 0 4 8 (77328550240995) true = box12133_5_gram164_right := by decide +kernel

private def box12133_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram164_left.bind (run row12133Orientation.signs 23 0x918551b451a4b1a254a1b2a1ba51a25151a954b851a45183b5a1ba41a94154b8b4985398b198ba859384b1849184))).map Grid.toRows)
private def box12133_5_gram165_run0 : Option (Grid 12) := box12133_5_gram165_run0Rows.map Grid.ofRows
private theorem box12133_5_gram165_run0_eq : (box12133_5_gram164_left.bind (run row12133Orientation.signs 23 0x918551b451a4b1a254a1b2a1ba51a25151a954b851a45183b5a1ba41a94154b8b4985398b198ba859384b1849184)) = box12133_5_gram165_run0 := by decide +kernel

private theorem box12133_5_gram165_run : box12133_5_gram164_left.bind (run row12133Orientation.signs 23 0x918551b451a4b1a254a1b2a1ba51a25151a954b851a45183b5a1ba41a94154b8b4985398b198ba859384b1849184) = box12133_5_gram165_run0 :=
  box12133_5_gram165_run0_eq

def box12133_5_gram165 : Tree 12 := .close 23 0x918551b451a4b1a254a1b2a1ba51a25151a954b851a45183b5a1ba41a94154b8b4985398b198ba859384b1849184
private theorem box12133_5_gram165_checked : box12133_5_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram164_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram165_run (by decide +kernel)

private def box12133_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram164_right.bind (run row12133Orientation.signs 20 0x72b1b231b7212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b38491844081a841))).map Grid.toRows)
private def box12133_5_gram166_run0 : Option (Grid 12) := box12133_5_gram166_run0Rows.map Grid.ofRows
private theorem box12133_5_gram166_run0_eq : (box12133_5_gram164_right.bind (run row12133Orientation.signs 20 0x72b1b231b7212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b38491844081a841)) = box12133_5_gram166_run0 := by decide +kernel

private theorem box12133_5_gram166_run : box12133_5_gram164_right.bind (run row12133Orientation.signs 20 0x72b1b231b7212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b38491844081a841) = box12133_5_gram166_run0 :=
  box12133_5_gram166_run0_eq

def box12133_5_gram166 : Tree 12 := .close 20 0x72b1b231b7212130321021b772b6b7a6b1a4b243b7a1ba414210b498b198ba85b38491844081a841
private theorem box12133_5_gram166_checked : box12133_5_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram166_run (by decide +kernel)

def box12133_5_gram164 : Tree 12 := .split 10 0x5183b5805398ba849384b08443814081a8418031 4 8 (77328550240995) box12133_5_gram165 box12133_5_gram166
private theorem box12133_5_gram164_checked : box12133_5_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram164_run box12133_5_gram164_left_eq box12133_5_gram164_right_eq box12133_5_gram165_checked box12133_5_gram166_checked

def box12133_5_gram160 : Tree 12 := .split 1 0x42a1 1 8 (137568341385063) box12133_5_gram161 box12133_5_gram164
private theorem box12133_5_gram160_checked : box12133_5_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram159_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram160_run box12133_5_gram160_left_eq box12133_5_gram160_right_eq box12133_5_gram161_checked box12133_5_gram164_checked

private theorem box12133_5_gram167_run : box12133_5_gram159_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram159_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram159_right

private def box12133_5_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram159_right 0 0 1 8 (137568341385063) false).map Grid.toRows)
private def box12133_5_gram167_left : Option (Grid 12) := box12133_5_gram167_leftRows.map Grid.ofRows
private theorem box12133_5_gram167_left_eq : splitChild? row12133Orientation.signs box12133_5_gram159_right 0 0 1 8 (137568341385063) false = box12133_5_gram167_left := by decide +kernel

private def box12133_5_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram159_right 0 0 1 8 (137568341385063) true).map Grid.toRows)
private def box12133_5_gram167_right : Option (Grid 12) := box12133_5_gram167_rightRows.map Grid.ofRows
private theorem box12133_5_gram167_right_eq : splitChild? row12133Orientation.signs box12133_5_gram159_right 0 0 1 8 (137568341385063) true = box12133_5_gram167_right := by decide +kernel

private def box12133_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram167_left.bind (run row12133Orientation.signs 32 0xa052a2b1b2a15081a251a051ba4151b8b1989185b1a451a454b8b598ba85b5a1b1a451a49580a84054b85098ba859084ba41a041b580b198519890b4ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_5_gram168_run0 : Option (Grid 12) := box12133_5_gram168_run0Rows.map Grid.ofRows
private theorem box12133_5_gram168_run0_eq : (box12133_5_gram167_left.bind (run row12133Orientation.signs 32 0xa052a2b1b2a15081a251a051ba4151b8b1989185b1a451a454b8b598ba85b5a1b1a451a49580a84054b85098ba859084ba41a041b580b198519890b4ba849184b0844081a8418031)) = box12133_5_gram168_run0 := by decide +kernel

private def box12133_5_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram168_run0.bind (run row12133Orientation.signs 4 0xa052a2b1b2a15081))).map Grid.toRows)
private def box12133_5_gram168_run32 : Option (Grid 12) := box12133_5_gram168_run32Rows.map Grid.ofRows
private theorem box12133_5_gram168_run32_eq : (box12133_5_gram168_run0.bind (run row12133Orientation.signs 4 0xa052a2b1b2a15081)) = box12133_5_gram168_run32 := by decide +kernel

private theorem box12133_5_gram168_run : box12133_5_gram167_left.bind (run row12133Orientation.signs 36 0xa052a2b1b2a15081a251a051ba4151b8b1989185b1a451a454b8b598ba85b5a1b1a451a49580a84054b85098ba859084ba41a041b580b198519890b4ba849184b0844081a8418031) = box12133_5_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa052a2b1b2a15081a251a051ba4151b8b1989185b1a451a454b8b598ba85b5a1b1a451a49580a84054b85098ba859084ba41a041b580b198519890b4ba849184b0844081a8418031 box12133_5_gram168_run0_eq (box12133_5_gram168_run32_eq)

def box12133_5_gram168 : Tree 12 := .close 36 0xa052a2b1b2a15081a251a051ba4151b8b1989185b1a451a454b8b598ba85b5a1b1a451a49580a84054b85098ba859084ba41a041b580b198519890b4ba849184b0844081a8418031
private theorem box12133_5_gram168_checked : box12133_5_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram168_run (by decide +kernel)

private def box12133_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram167_right.bind (run row12133Orientation.signs 32 0xb0a2b052a052a2b1b5a1b2a15081ba51a251ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183a041b5805398b198ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_5_gram169_run0 : Option (Grid 12) := box12133_5_gram169_run0Rows.map Grid.ofRows
private theorem box12133_5_gram169_run0_eq : (box12133_5_gram167_right.bind (run row12133Orientation.signs 32 0xb0a2b052a052a2b1b5a1b2a15081ba51a251ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183a041b5805398b198ba8493849184b08443814081a8418031)) = box12133_5_gram169_run0 := by decide +kernel

private def box12133_5_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram169_run0.bind (run row12133Orientation.signs 3 0xb0a2b052a052))).map Grid.toRows)
private def box12133_5_gram169_run32 : Option (Grid 12) := box12133_5_gram169_run32Rows.map Grid.ofRows
private theorem box12133_5_gram169_run32_eq : (box12133_5_gram169_run0.bind (run row12133Orientation.signs 3 0xb0a2b052a052)) = box12133_5_gram169_run32 := by decide +kernel

private theorem box12133_5_gram169_run : box12133_5_gram167_right.bind (run row12133Orientation.signs 35 0xb0a2b052a052a2b1b5a1b2a15081ba51a251ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183a041b5805398b198ba8493849184b08443814081a8418031) = box12133_5_gram169_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb0a2b052a052a2b1b5a1b2a15081ba51a251ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183a041b5805398b198ba8493849184b08443814081a8418031 box12133_5_gram169_run0_eq (box12133_5_gram169_run32_eq)

def box12133_5_gram169 : Tree 12 := .close 35 0xb0a2b052a052a2b1b5a1b2a15081ba51a251ba41b1989185b1a451a454b8ba85b5a1ba41b1a451a454b8ba855183a041b5805398b198ba8493849184b08443814081a8418031
private theorem box12133_5_gram169_checked : box12133_5_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram169_run (by decide +kernel)

def box12133_5_gram167 : Tree 12 := .split 0 0x0 1 8 (137568341385063) box12133_5_gram168 box12133_5_gram169
private theorem box12133_5_gram167_checked : box12133_5_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram159_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram167_run box12133_5_gram167_left_eq box12133_5_gram167_right_eq box12133_5_gram168_checked box12133_5_gram169_checked

def box12133_5_gram159 : Tree 12 := .split 1 0xb498 1 10 (89116408366095) box12133_5_gram160 box12133_5_gram167
private theorem box12133_5_gram159_checked : box12133_5_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram139_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram159_run box12133_5_gram159_left_eq box12133_5_gram159_right_eq box12133_5_gram160_checked box12133_5_gram167_checked

def box12133_5_gram139 : Tree 12 := .split 0 0x0 4 8 (57880218239892) box12133_5_gram140 box12133_5_gram159
theorem box12133_5_gram139_checked : box12133_5_gram139.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram138_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram139_run box12133_5_gram139_left_eq box12133_5_gram139_right_eq box12133_5_gram140_checked box12133_5_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
