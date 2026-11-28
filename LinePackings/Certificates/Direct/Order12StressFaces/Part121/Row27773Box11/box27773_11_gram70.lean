module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box11.Bounds

/-! # Gram checks for row 27773 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram56_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_11_gram70_run0 : Option (Grid 12) := box27773_11_gram70_run0Rows.map Grid.ofRows
private theorem box27773_11_gram70_run0_eq : (box27773_11_gram56_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_11_gram70_run0 := by decide +kernel

private theorem box27773_11_gram70_run : box27773_11_gram56_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_11_gram70_run0 :=
  box27773_11_gram70_run0_eq

private def box27773_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram70_run0 0 0 0 5 (141247229609602) false).map Grid.toRows)
private def box27773_11_gram70_left : Option (Grid 12) := box27773_11_gram70_leftRows.map Grid.ofRows
private theorem box27773_11_gram70_left_eq : splitChild? row27773Orientation.signs box27773_11_gram70_run0 0 0 0 5 (141247229609602) false = box27773_11_gram70_left := by decide +kernel

private def box27773_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram70_run0 0 0 0 5 (141247229609602) true).map Grid.toRows)
private def box27773_11_gram70_right : Option (Grid 12) := box27773_11_gram70_rightRows.map Grid.ofRows
private theorem box27773_11_gram70_right_eq : splitChild? row27773Orientation.signs box27773_11_gram70_run0 0 0 0 5 (141247229609602) true = box27773_11_gram70_right := by decide +kernel

private theorem box27773_11_gram71_run : box27773_11_gram70_left.bind (run row27773Orientation.signs 0 0x0) = box27773_11_gram70_left :=
  run_from_zero row27773Orientation.signs 0 box27773_11_gram70_left

private def box27773_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram70_left 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box27773_11_gram71_left : Option (Grid 12) := box27773_11_gram71_leftRows.map Grid.ofRows
private theorem box27773_11_gram71_left_eq : splitChild? row27773Orientation.signs box27773_11_gram70_left 0 0 1 2 (73850986329107) false = box27773_11_gram71_left := by decide +kernel

private def box27773_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram70_left 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box27773_11_gram71_right : Option (Grid 12) := box27773_11_gram71_rightRows.map Grid.ofRows
private theorem box27773_11_gram71_right_eq : splitChild? row27773Orientation.signs box27773_11_gram70_left 0 0 1 2 (73850986329107) true = box27773_11_gram71_right := by decide +kernel

private def box27773_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram71_left.bind (run row27773Orientation.signs 7 0xa621a2656152a281827152103210))).map Grid.toRows)
private def box27773_11_gram72_run0 : Option (Grid 12) := box27773_11_gram72_run0Rows.map Grid.ofRows
private theorem box27773_11_gram72_run0_eq : (box27773_11_gram71_left.bind (run row27773Orientation.signs 7 0xa621a2656152a281827152103210)) = box27773_11_gram72_run0 := by decide +kernel

private theorem box27773_11_gram72_run : box27773_11_gram71_left.bind (run row27773Orientation.signs 7 0xa621a2656152a281827152103210) = box27773_11_gram72_run0 :=
  box27773_11_gram72_run0_eq

private def box27773_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram72_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27773_11_gram72_left : Option (Grid 12) := box27773_11_gram72_leftRows.map Grid.ofRows
private theorem box27773_11_gram72_left_eq : splitChild? row27773Orientation.signs box27773_11_gram72_run0 0 0 0 5 (130084915540918) false = box27773_11_gram72_left := by decide +kernel

private def box27773_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram72_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27773_11_gram72_right : Option (Grid 12) := box27773_11_gram72_rightRows.map Grid.ofRows
private theorem box27773_11_gram72_right_eq : splitChild? row27773Orientation.signs box27773_11_gram72_run0 0 0 0 5 (130084915540918) true = box27773_11_gram72_right := by decide +kernel

private def box27773_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram72_left.bind (run row27773Orientation.signs 23 0x73a871547532a32173a8a2818271a7217154753273a8a721a32171547532a28173a882a1a721a321a26553105210))).map Grid.toRows)
private def box27773_11_gram73_run0 : Option (Grid 12) := box27773_11_gram73_run0Rows.map Grid.ofRows
private theorem box27773_11_gram73_run0_eq : (box27773_11_gram72_left.bind (run row27773Orientation.signs 23 0x73a871547532a32173a8a2818271a7217154753273a8a721a32171547532a28173a882a1a721a321a26553105210)) = box27773_11_gram73_run0 := by decide +kernel

private theorem box27773_11_gram73_run : box27773_11_gram72_left.bind (run row27773Orientation.signs 23 0x73a871547532a32173a8a2818271a7217154753273a8a721a32171547532a28173a882a1a721a321a26553105210) = box27773_11_gram73_run0 :=
  box27773_11_gram73_run0_eq

private def box27773_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram73_run0 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27773_11_gram73_left : Option (Grid 12) := box27773_11_gram73_leftRows.map Grid.ofRows
private theorem box27773_11_gram73_left_eq : splitChild? row27773Orientation.signs box27773_11_gram73_run0 0 0 1 2 (65791817008439) false = box27773_11_gram73_left := by decide +kernel

private def box27773_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram73_run0 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27773_11_gram73_right : Option (Grid 12) := box27773_11_gram73_rightRows.map Grid.ofRows
private theorem box27773_11_gram73_right_eq : splitChild? row27773Orientation.signs box27773_11_gram73_run0 0 0 1 2 (65791817008439) true = box27773_11_gram73_right := by decide +kernel

private def box27773_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram73_left.bind (run row27773Orientation.signs 15 0xa382a35282a1a2818271a2657154a1527532813282a1a281827152103210))).map Grid.toRows)
private def box27773_11_gram74_run0 : Option (Grid 12) := box27773_11_gram74_run0Rows.map Grid.ofRows
private theorem box27773_11_gram74_run0_eq : (box27773_11_gram73_left.bind (run row27773Orientation.signs 15 0xa382a35282a1a2818271a2657154a1527532813282a1a281827152103210)) = box27773_11_gram74_run0 := by decide +kernel

private theorem box27773_11_gram74_run : box27773_11_gram73_left.bind (run row27773Orientation.signs 15 0xa382a35282a1a2818271a2657154a1527532813282a1a281827152103210) = box27773_11_gram74_run0 :=
  box27773_11_gram74_run0_eq

def box27773_11_gram74 : Tree 12 := .close 15 0xa382a35282a1a2818271a2657154a1527532813282a1a281827152103210
private theorem box27773_11_gram74_checked : box27773_11_gram74.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram74_run (by decide +kernel)

private def box27773_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram73_right.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210))).map Grid.toRows)
private def box27773_11_gram75_run0 : Option (Grid 12) := box27773_11_gram75_run0Rows.map Grid.ofRows
private theorem box27773_11_gram75_run0_eq : (box27773_11_gram73_right.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210)) = box27773_11_gram75_run0 := by decide +kernel

private theorem box27773_11_gram75_run : box27773_11_gram73_right.bind (run row27773Orientation.signs 11 0x51747532713273a8a721a321a2657154753252103210) = box27773_11_gram75_run0 :=
  box27773_11_gram75_run0_eq

def box27773_11_gram75 : Tree 12 := .close 11 0x51747532713273a8a721a321a2657154753252103210
private theorem box27773_11_gram75_checked : box27773_11_gram75.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram75_run (by decide +kernel)

def box27773_11_gram73 : Tree 12 := .split 23 0x73a871547532a32173a8a2818271a7217154753273a8a721a32171547532a28173a882a1a721a321a26553105210 1 2 (65791817008439) box27773_11_gram74 box27773_11_gram75
private theorem box27773_11_gram73_checked : box27773_11_gram73.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram73_run box27773_11_gram73_left_eq box27773_11_gram73_right_eq box27773_11_gram74_checked box27773_11_gram75_checked

private def box27773_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram72_right.bind (run row27773Orientation.signs 32 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194975390537532a2818271954073a8a721a32143907194975390537532a281954073a8a065905382a1a721a32191509540a2659053615260524051954053105210))).map Grid.toRows)
private def box27773_11_gram76_run0 : Option (Grid 12) := box27773_11_gram76_run0Rows.map Grid.ofRows
private theorem box27773_11_gram76_run0_eq : (box27773_11_gram72_right.bind (run row27773Orientation.signs 32 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194975390537532a2818271954073a8a721a32143907194975390537532a281954073a8a065905382a1a721a32191509540a2659053615260524051954053105210)) = box27773_11_gram76_run0 := by decide +kernel

private def box27773_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram76_run0.bind (run row27773Orientation.signs 23 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194))).map Grid.toRows)
private def box27773_11_gram76_run32 : Option (Grid 12) := box27773_11_gram76_run32Rows.map Grid.ofRows
private theorem box27773_11_gram76_run32_eq : (box27773_11_gram76_run0.bind (run row27773Orientation.signs 23 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194)) = box27773_11_gram76_run32 := by decide +kernel

private theorem box27773_11_gram76_run : box27773_11_gram72_right.bind (run row27773Orientation.signs 55 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194975390537532a2818271954073a8a721a32143907194975390537532a281954073a8a065905382a1a721a32191509540a2659053615260524051954053105210) = box27773_11_gram76_run32 :=
  run_from_eq row27773Orientation.signs 32 23 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194975390537532a2818271954073a8a721a32143907194975390537532a281954073a8a065905382a1a721a32191509540a2659053615260524051954053105210 box27773_11_gram76_run0_eq (box27773_11_gram76_run32_eq)

private def box27773_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram76_run32 0 0 1 2 (65791817008439) false).map Grid.toRows)
private def box27773_11_gram76_left : Option (Grid 12) := box27773_11_gram76_leftRows.map Grid.ofRows
private theorem box27773_11_gram76_left_eq : splitChild? row27773Orientation.signs box27773_11_gram76_run32 0 0 1 2 (65791817008439) false = box27773_11_gram76_left := by decide +kernel

private def box27773_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram76_run32 0 0 1 2 (65791817008439) true).map Grid.toRows)
private def box27773_11_gram76_right : Option (Grid 12) := box27773_11_gram76_rightRows.map Grid.ofRows
private theorem box27773_11_gram76_right_eq : splitChild? row27773Orientation.signs box27773_11_gram76_run32 0 0 1 2 (65791817008439) true = box27773_11_gram76_right := by decide +kernel

private def box27773_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram76_left.bind (run row27773Orientation.signs 19 0x53a2a38282a1a2818271a175a26571949754975375328132713282a1a7818271732152103210))).map Grid.toRows)
private def box27773_11_gram77_run0 : Option (Grid 12) := box27773_11_gram77_run0Rows.map Grid.ofRows
private theorem box27773_11_gram77_run0_eq : (box27773_11_gram76_left.bind (run row27773Orientation.signs 19 0x53a2a38282a1a2818271a175a26571949754975375328132713282a1a7818271732152103210)) = box27773_11_gram77_run0 := by decide +kernel

private theorem box27773_11_gram77_run : box27773_11_gram76_left.bind (run row27773Orientation.signs 19 0x53a2a38282a1a2818271a175a26571949754975375328132713282a1a7818271732152103210) = box27773_11_gram77_run0 :=
  box27773_11_gram77_run0_eq

def box27773_11_gram77 : Tree 12 := .close 19 0x53a2a38282a1a2818271a175a26571949754975375328132713282a1a7818271732152103210
private theorem box27773_11_gram77_checked : box27773_11_gram77.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram77_run (by decide +kernel)

private def box27773_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram76_right.bind (run row27773Orientation.signs 32 0x1053536263b9b3a6b376b7a5b593a382b3428271a721a621762163214321b49096509640a2657194b0649753b0626152605275326021b4a0a450425052103210))).map Grid.toRows)
private def box27773_11_gram78_run0 : Option (Grid 12) := box27773_11_gram78_run0Rows.map Grid.ofRows
private theorem box27773_11_gram78_run0_eq : (box27773_11_gram76_right.bind (run row27773Orientation.signs 32 0x1053536263b9b3a6b376b7a5b593a382b3428271a721a621762163214321b49096509640a2657194b0649753b0626152605275326021b4a0a450425052103210)) = box27773_11_gram78_run0 := by decide +kernel

private theorem box27773_11_gram78_run : box27773_11_gram76_right.bind (run row27773Orientation.signs 32 0x1053536263b9b3a6b376b7a5b593a382b3428271a721a621762163214321b49096509640a2657194b0649753b0626152605275326021b4a0a450425052103210) = box27773_11_gram78_run0 :=
  box27773_11_gram78_run0_eq

def box27773_11_gram78 : Tree 12 := .close 32 0x1053536263b9b3a6b376b7a5b593a382b3428271a721a621762163214321b49096509640a2657194b0649753b0626152605275326021b4a0a450425052103210
private theorem box27773_11_gram78_checked : box27773_11_gram78.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram78_run (by decide +kernel)

def box27773_11_gram76 : Tree 12 := .split 55 0x73a87194a0839753a721954073a87194b264b0649753905375328032a321954073a8a28182714231a721a3217194975390537532a2818271954073a8a721a32143907194975390537532a281954073a8a065905382a1a721a32191509540a2659053615260524051954053105210 1 2 (65791817008439) box27773_11_gram77 box27773_11_gram78
private theorem box27773_11_gram76_checked : box27773_11_gram76.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram72_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram76_run box27773_11_gram76_left_eq box27773_11_gram76_right_eq box27773_11_gram77_checked box27773_11_gram78_checked

def box27773_11_gram72 : Tree 12 := .split 7 0xa621a2656152a281827152103210 0 5 (130084915540918) box27773_11_gram73 box27773_11_gram76
private theorem box27773_11_gram72_checked : box27773_11_gram72.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram72_run box27773_11_gram72_left_eq box27773_11_gram72_right_eq box27773_11_gram73_checked box27773_11_gram76_checked

private def box27773_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram71_right.bind (run row27773Orientation.signs 11 0xa6219875a265975461527532a2818271823152103210))).map Grid.toRows)
private def box27773_11_gram79_run0 : Option (Grid 12) := box27773_11_gram79_run0Rows.map Grid.ofRows
private theorem box27773_11_gram79_run0_eq : (box27773_11_gram71_right.bind (run row27773Orientation.signs 11 0xa6219875a265975461527532a2818271823152103210)) = box27773_11_gram79_run0 := by decide +kernel

private theorem box27773_11_gram79_run : box27773_11_gram71_right.bind (run row27773Orientation.signs 11 0xa6219875a265975461527532a2818271823152103210) = box27773_11_gram79_run0 :=
  box27773_11_gram79_run0_eq

private def box27773_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram79_run0 0 0 0 5 (130084915540918) false).map Grid.toRows)
private def box27773_11_gram79_left : Option (Grid 12) := box27773_11_gram79_leftRows.map Grid.ofRows
private theorem box27773_11_gram79_left_eq : splitChild? row27773Orientation.signs box27773_11_gram79_run0 0 0 0 5 (130084915540918) false = box27773_11_gram79_left := by decide +kernel

private def box27773_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram79_run0 0 0 0 5 (130084915540918) true).map Grid.toRows)
private def box27773_11_gram79_right : Option (Grid 12) := box27773_11_gram79_rightRows.map Grid.ofRows
private theorem box27773_11_gram79_right_eq : splitChild? row27773Orientation.signs box27773_11_gram79_run0 0 0 0 5 (130084915540918) true = box27773_11_gram79_right := by decide +kernel

private def box27773_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram79_left.bind (run row27773Orientation.signs 11 0x8132905382a191509540a26590534051435053105210))).map Grid.toRows)
private def box27773_11_gram80_run0 : Option (Grid 12) := box27773_11_gram80_run0Rows.map Grid.ofRows
private theorem box27773_11_gram80_run0_eq : (box27773_11_gram79_left.bind (run row27773Orientation.signs 11 0x8132905382a191509540a26590534051435053105210)) = box27773_11_gram80_run0 := by decide +kernel

private theorem box27773_11_gram80_run : box27773_11_gram79_left.bind (run row27773Orientation.signs 11 0x8132905382a191509540a26590534051435053105210) = box27773_11_gram80_run0 :=
  box27773_11_gram80_run0_eq

private def box27773_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram80_run0 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27773_11_gram80_left : Option (Grid 12) := box27773_11_gram80_leftRows.map Grid.ofRows
private theorem box27773_11_gram80_left_eq : splitChild? row27773Orientation.signs box27773_11_gram80_run0 0 0 1 2 (81910155649775) false = box27773_11_gram80_left := by decide +kernel

private def box27773_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram80_run0 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27773_11_gram80_right : Option (Grid 12) := box27773_11_gram80_rightRows.map Grid.ofRows
private theorem box27773_11_gram80_right_eq : splitChild? row27773Orientation.signs box27773_11_gram80_run0 0 0 1 2 (81910155649775) true = box27773_11_gram80_right := by decide +kernel

private def box27773_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram80_left.bind (run row27773Orientation.signs 32 0xb1626152b13252b6b365b265b593b193b243b342b49063b9b5a6b296b062b342b032a62143216021b4a09650a4509640a065b264a083925363526152605280324251a32152103210))).map Grid.toRows)
private def box27773_11_gram81_run0 : Option (Grid 12) := box27773_11_gram81_run0Rows.map Grid.ofRows
private theorem box27773_11_gram81_run0_eq : (box27773_11_gram80_left.bind (run row27773Orientation.signs 32 0xb1626152b13252b6b365b265b593b193b243b342b49063b9b5a6b296b062b342b032a62143216021b4a09650a4509640a065b264a083925363526152605280324251a32152103210)) = box27773_11_gram81_run0 := by decide +kernel

private def box27773_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram81_run0.bind (run row27773Orientation.signs 4 0xb1626152b13252b6))).map Grid.toRows)
private def box27773_11_gram81_run32 : Option (Grid 12) := box27773_11_gram81_run32Rows.map Grid.ofRows
private theorem box27773_11_gram81_run32_eq : (box27773_11_gram81_run0.bind (run row27773Orientation.signs 4 0xb1626152b13252b6)) = box27773_11_gram81_run32 := by decide +kernel

private theorem box27773_11_gram81_run : box27773_11_gram80_left.bind (run row27773Orientation.signs 36 0xb1626152b13252b6b365b265b593b193b243b342b49063b9b5a6b296b062b342b032a62143216021b4a09650a4509640a065b264a083925363526152605280324251a32152103210) = box27773_11_gram81_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0xb1626152b13252b6b365b265b593b193b243b342b49063b9b5a6b296b062b342b032a62143216021b4a09650a4509640a065b264a083925363526152605280324251a32152103210 box27773_11_gram81_run0_eq (box27773_11_gram81_run32_eq)

def box27773_11_gram81 : Tree 12 := .close 36 0xb1626152b13252b6b365b265b593b193b243b342b49063b9b5a6b296b062b342b032a62143216021b4a09650a4509640a065b264a083925363526152605280324251a32152103210
private theorem box27773_11_gram81_checked : box27773_11_gram81.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram81_run (by decide +kernel)

private def box27773_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram80_right.bind (run row27773Orientation.signs 31 0x10a5a154a083a453a382a182a43282a1a281a3214321a490a980a265a065a0839853a3826052604285328132803282a1a28142518231a621a32152103210))).map Grid.toRows)
private def box27773_11_gram82_run0 : Option (Grid 12) := box27773_11_gram82_run0Rows.map Grid.ofRows
private theorem box27773_11_gram82_run0_eq : (box27773_11_gram80_right.bind (run row27773Orientation.signs 31 0x10a5a154a083a453a382a182a43282a1a281a3214321a490a980a265a065a0839853a3826052604285328132803282a1a28142518231a621a32152103210)) = box27773_11_gram82_run0 := by decide +kernel

private theorem box27773_11_gram82_run : box27773_11_gram80_right.bind (run row27773Orientation.signs 31 0x10a5a154a083a453a382a182a43282a1a281a3214321a490a980a265a065a0839853a3826052604285328132803282a1a28142518231a621a32152103210) = box27773_11_gram82_run0 :=
  box27773_11_gram82_run0_eq

def box27773_11_gram82 : Tree 12 := .close 31 0x10a5a154a083a453a382a182a43282a1a281a3214321a490a980a265a065a0839853a3826052604285328132803282a1a28142518231a621a32152103210
private theorem box27773_11_gram82_checked : box27773_11_gram82.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram82_run (by decide +kernel)

def box27773_11_gram80 : Tree 12 := .split 11 0x8132905382a191509540a26590534051435053105210 1 2 (81910155649775) box27773_11_gram81 box27773_11_gram82
private theorem box27773_11_gram80_checked : box27773_11_gram80.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram79_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram80_run box27773_11_gram80_left_eq box27773_11_gram80_right_eq box27773_11_gram81_checked box27773_11_gram82_checked

private def box27773_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram79_right.bind (run row27773Orientation.signs 32 0xa0838132b032803282a1a781a27196507194975390539640954073a8b5a6a495a0659053a781a721a621a421a321602143509540a2657194975497539053914361526052753242514051435053105210))).map Grid.toRows)
private def box27773_11_gram83_run0 : Option (Grid 12) := box27773_11_gram83_run0Rows.map Grid.ofRows
private theorem box27773_11_gram83_run0_eq : (box27773_11_gram79_right.bind (run row27773Orientation.signs 32 0xa0838132b032803282a1a781a27196507194975390539640954073a8b5a6a495a0659053a781a721a621a421a321602143509540a2657194975497539053914361526052753242514051435053105210)) = box27773_11_gram83_run0 := by decide +kernel

private def box27773_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram83_run0.bind (run row27773Orientation.signs 8 0xa0838132b032803282a1a781a2719650))).map Grid.toRows)
private def box27773_11_gram83_run32 : Option (Grid 12) := box27773_11_gram83_run32Rows.map Grid.ofRows
private theorem box27773_11_gram83_run32_eq : (box27773_11_gram83_run0.bind (run row27773Orientation.signs 8 0xa0838132b032803282a1a781a2719650)) = box27773_11_gram83_run32 := by decide +kernel

private theorem box27773_11_gram83_run : box27773_11_gram79_right.bind (run row27773Orientation.signs 40 0xa0838132b032803282a1a781a27196507194975390539640954073a8b5a6a495a0659053a781a721a621a421a321602143509540a2657194975497539053914361526052753242514051435053105210) = box27773_11_gram83_run32 :=
  run_from_eq row27773Orientation.signs 32 8 0xa0838132b032803282a1a781a27196507194975390539640954073a8b5a6a495a0659053a781a721a621a421a321602143509540a2657194975497539053914361526052753242514051435053105210 box27773_11_gram83_run0_eq (box27773_11_gram83_run32_eq)

private def box27773_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram83_run32 0 0 1 2 (81910155649775) false).map Grid.toRows)
private def box27773_11_gram83_left : Option (Grid 12) := box27773_11_gram83_leftRows.map Grid.ofRows
private theorem box27773_11_gram83_left_eq : splitChild? row27773Orientation.signs box27773_11_gram83_run32 0 0 1 2 (81910155649775) false = box27773_11_gram83_left := by decide +kernel

private def box27773_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_11_gram83_run32 0 0 1 2 (81910155649775) true).map Grid.toRows)
private def box27773_11_gram83_right : Option (Grid 12) := box27773_11_gram83_rightRows.map Grid.ofRows
private theorem box27773_11_gram83_right_eq : splitChild? row27773Orientation.signs box27773_11_gram83_run32 0 0 1 2 (81910155649775) true = box27773_11_gram83_right := by decide +kernel

private def box27773_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram83_left.bind (run row27773Orientation.signs 32 0x63ba63a8a3b6b3a6b376b7a5a38282a18271a721a62186217621a321632163b9b3a973a8a2657194a9749754975361527532813286a182a1a2718271a721a421a321732152103210))).map Grid.toRows)
private def box27773_11_gram84_run0 : Option (Grid 12) := box27773_11_gram84_run0Rows.map Grid.ofRows
private theorem box27773_11_gram84_run0_eq : (box27773_11_gram83_left.bind (run row27773Orientation.signs 32 0x63ba63a8a3b6b3a6b376b7a5a38282a18271a721a62186217621a321632163b9b3a973a8a2657194a9749754975361527532813286a182a1a2718271a721a421a321732152103210)) = box27773_11_gram84_run0 := by decide +kernel

private def box27773_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram84_run0.bind (run row27773Orientation.signs 4 0x63ba63a8a3b6b3a6))).map Grid.toRows)
private def box27773_11_gram84_run32 : Option (Grid 12) := box27773_11_gram84_run32Rows.map Grid.ofRows
private theorem box27773_11_gram84_run32_eq : (box27773_11_gram84_run0.bind (run row27773Orientation.signs 4 0x63ba63a8a3b6b3a6)) = box27773_11_gram84_run32 := by decide +kernel

private theorem box27773_11_gram84_run : box27773_11_gram83_left.bind (run row27773Orientation.signs 36 0x63ba63a8a3b6b3a6b376b7a5a38282a18271a721a62186217621a321632163b9b3a973a8a2657194a9749754975361527532813286a182a1a2718271a721a421a321732152103210) = box27773_11_gram84_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0x63ba63a8a3b6b3a6b376b7a5a38282a18271a721a62186217621a321632163b9b3a973a8a2657194a9749754975361527532813286a182a1a2718271a721a421a321732152103210 box27773_11_gram84_run0_eq (box27773_11_gram84_run32_eq)

def box27773_11_gram84 : Tree 12 := .close 36 0x63ba63a8a3b6b3a6b376b7a5a38282a18271a721a62186217621a321632163b9b3a973a8a2657194a9749754975361527532813286a182a1a2718271a721a421a321732152103210
private theorem box27773_11_gram84_checked : box27773_11_gram84.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27773_11_gram84_run (by decide +kernel)

private def box27773_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram83_right.bind (run row27773Orientation.signs 21 0x5162613263b9b376b7a576a5b794975463526152b342a732753242517621a32173216321b4a052103210))).map Grid.toRows)
private def box27773_11_gram85_run0 : Option (Grid 12) := box27773_11_gram85_run0Rows.map Grid.ofRows
private theorem box27773_11_gram85_run0_eq : (box27773_11_gram83_right.bind (run row27773Orientation.signs 21 0x5162613263b9b376b7a576a5b794975463526152b342a732753242517621a32173216321b4a052103210)) = box27773_11_gram85_run0 := by decide +kernel

private theorem box27773_11_gram85_run : box27773_11_gram83_right.bind (run row27773Orientation.signs 21 0x5162613263b9b376b7a576a5b794975463526152b342a732753242517621a32173216321b4a052103210) = box27773_11_gram85_run0 :=
  box27773_11_gram85_run0_eq

def box27773_11_gram85 : Tree 12 := .close 21 0x5162613263b9b376b7a576a5b794975463526152b342a732753242517621a32173216321b4a052103210
private theorem box27773_11_gram85_checked : box27773_11_gram85.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram85_run (by decide +kernel)

def box27773_11_gram83 : Tree 12 := .split 40 0xa0838132b032803282a1a781a27196507194975390539640954073a8b5a6a495a0659053a781a721a621a421a321602143509540a2657194975497539053914361526052753242514051435053105210 1 2 (81910155649775) box27773_11_gram84 box27773_11_gram85
private theorem box27773_11_gram83_checked : box27773_11_gram83.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram79_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram83_run box27773_11_gram83_left_eq box27773_11_gram83_right_eq box27773_11_gram84_checked box27773_11_gram85_checked

def box27773_11_gram79 : Tree 12 := .split 11 0xa6219875a265975461527532a2818271823152103210 0 5 (130084915540918) box27773_11_gram80 box27773_11_gram83
private theorem box27773_11_gram79_checked : box27773_11_gram79.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram79_run box27773_11_gram79_left_eq box27773_11_gram79_right_eq box27773_11_gram80_checked box27773_11_gram83_checked

def box27773_11_gram71 : Tree 12 := .split 0 0x0 1 2 (73850986329107) box27773_11_gram72 box27773_11_gram79
private theorem box27773_11_gram71_checked : box27773_11_gram71.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27773_11_gram71_run box27773_11_gram71_left_eq box27773_11_gram71_right_eq box27773_11_gram72_checked box27773_11_gram79_checked

private def box27773_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram70_right.bind (run row27773Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_11_gram86_run0 : Option (Grid 12) := box27773_11_gram86_run0Rows.map Grid.ofRows
private theorem box27773_11_gram86_run0_eq : (box27773_11_gram70_right.bind (run row27773Orientation.signs 32 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310)) = box27773_11_gram86_run0 := by decide +kernel

private def box27773_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram86_run0.bind (run row27773Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053))).map Grid.toRows)
private def box27773_11_gram86_run32 : Option (Grid 12) := box27773_11_gram86_run32Rows.map Grid.ofRows
private theorem box27773_11_gram86_run32_eq : (box27773_11_gram86_run0.bind (run row27773Orientation.signs 32 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053)) = box27773_11_gram86_run32 := by decide +kernel

private def box27773_11_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_11_gram86_run32.bind (run row27773Orientation.signs 9 0x503153909540509390539051405153414031))).map Grid.toRows)
private def box27773_11_gram86_run64 : Option (Grid 12) := box27773_11_gram86_run64Rows.map Grid.ofRows
private theorem box27773_11_gram86_run64_eq : (box27773_11_gram86_run32.bind (run row27773Orientation.signs 9 0x503153909540509390539051405153414031)) = box27773_11_gram86_run64 := by decide +kernel

private theorem box27773_11_gram86_run : box27773_11_gram70_right.bind (run row27773Orientation.signs 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310) = box27773_11_gram86_run64 :=
  run_from_eq row27773Orientation.signs 32 41 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310 box27773_11_gram86_run0_eq (run_from_eq row27773Orientation.signs 32 9 0x50315390954050939053905140515341403153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053 box27773_11_gram86_run32_eq (box27773_11_gram86_run64_eq))

def box27773_11_gram86 : Tree 12 := .close 73 0x5031539095405093905390514051534140315390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954043105094905353414031439095404310509490434031439090434390431090534051435095405310
private theorem box27773_11_gram86_checked : box27773_11_gram86.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box27773_11_gram86_run (by decide +kernel)

def box27773_11_gram70 : Tree 12 := .split 2 0x63203210 0 5 (141247229609602) box27773_11_gram71 box27773_11_gram86
theorem box27773_11_gram70_checked : box27773_11_gram70.checkToFrom row27773Orientation.signs (fun _ => false) box27773_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27773_11_gram70_run box27773_11_gram70_left_eq box27773_11_gram70_right_eq box27773_11_gram71_checked box27773_11_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
