module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_15_gram2_run : box27654_15_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram1_left

private def box27654_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram1_left 0 0 0 7 (82322850423057) false).map Grid.toRows)
private def box27654_15_gram2_left : Option (Grid 12) := box27654_15_gram2_leftRows.map Grid.ofRows
private theorem box27654_15_gram2_left_eq : splitChild? row27654Orientation.signs box27654_15_gram1_left 0 0 0 7 (82322850423057) false = box27654_15_gram2_left := by decide +kernel

private def box27654_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram1_left 0 0 0 7 (82322850423057) true).map Grid.toRows)
private def box27654_15_gram2_right : Option (Grid 12) := box27654_15_gram2_rightRows.map Grid.ofRows
private theorem box27654_15_gram2_right_eq : splitChild? row27654Orientation.signs box27654_15_gram1_left 0 0 0 7 (82322850423057) true = box27654_15_gram2_right := by decide +kernel

private def box27654_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram2_left.bind (run row27654Orientation.signs 27 0x20b7b287b084b07470828072408187418490987084708193718270828072879084909180987097409174974197809180983087208072))).map Grid.toRows)
private def box27654_15_gram3_run0 : Option (Grid 12) := box27654_15_gram3_run0Rows.map Grid.ofRows
private theorem box27654_15_gram3_run0_eq : (box27654_15_gram2_left.bind (run row27654Orientation.signs 27 0x20b7b287b084b07470828072408187418490987084708193718270828072879084909180987097409174974197809180983087208072)) = box27654_15_gram3_run0 := by decide +kernel

private theorem box27654_15_gram3_run : box27654_15_gram2_left.bind (run row27654Orientation.signs 27 0x20b7b287b084b07470828072408187418490987084708193718270828072879084909180987097409174974197809180983087208072) = box27654_15_gram3_run0 :=
  box27654_15_gram3_run0_eq

def box27654_15_gram3 : Tree 12 := .close 27 0x20b7b287b084b07470828072408187418490987084708193718270828072879084909180987097409174974197809180983087208072
private theorem box27654_15_gram3_checked : box27654_15_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram3_run (by decide +kernel)

private theorem box27654_15_gram4_run : box27654_15_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram2_right

private def box27654_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram2_right 0 0 1 7 (-128767452263185) false).map Grid.toRows)
private def box27654_15_gram4_left : Option (Grid 12) := box27654_15_gram4_leftRows.map Grid.ofRows
private theorem box27654_15_gram4_left_eq : splitChild? row27654Orientation.signs box27654_15_gram2_right 0 0 1 7 (-128767452263185) false = box27654_15_gram4_left := by decide +kernel

private def box27654_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram2_right 0 0 1 7 (-128767452263185) true).map Grid.toRows)
private def box27654_15_gram4_right : Option (Grid 12) := box27654_15_gram4_rightRows.map Grid.ofRows
private theorem box27654_15_gram4_right_eq : splitChild? row27654Orientation.signs box27654_15_gram2_right 0 0 1 7 (-128767452263185) true = box27654_15_gram4_right := by decide +kernel

private def box27654_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram5_run0 : Option (Grid 12) := box27654_15_gram5_run0Rows.map Grid.ofRows
private theorem box27654_15_gram5_run0_eq : (box27654_15_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram5_run0 := by decide +kernel

private theorem box27654_15_gram5_run : box27654_15_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram5_run0 :=
  box27654_15_gram5_run0_eq

def box27654_15_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram5_checked : box27654_15_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram5_run (by decide +kernel)

private def box27654_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_15_gram6_run0 : Option (Grid 12) := box27654_15_gram6_run0Rows.map Grid.ofRows
private theorem box27654_15_gram6_run0_eq : (box27654_15_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_15_gram6_run0 := by decide +kernel

private theorem box27654_15_gram6_run : box27654_15_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_15_gram6_run0 :=
  box27654_15_gram6_run0_eq

private def box27654_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram6_run0 0 0 0 7 (101612142261832) false).map Grid.toRows)
private def box27654_15_gram6_left : Option (Grid 12) := box27654_15_gram6_leftRows.map Grid.ofRows
private theorem box27654_15_gram6_left_eq : splitChild? row27654Orientation.signs box27654_15_gram6_run0 0 0 0 7 (101612142261832) false = box27654_15_gram6_left := by decide +kernel

private def box27654_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram6_run0 0 0 0 7 (101612142261832) true).map Grid.toRows)
private def box27654_15_gram6_right : Option (Grid 12) := box27654_15_gram6_rightRows.map Grid.ofRows
private theorem box27654_15_gram6_right_eq : splitChild? row27654Orientation.signs box27654_15_gram6_run0 0 0 0 7 (101612142261832) true = box27654_15_gram6_right := by decide +kernel

private def box27654_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram6_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_15_gram7_run0 : Option (Grid 12) := box27654_15_gram7_run0Rows.map Grid.ofRows
private theorem box27654_15_gram7_run0_eq : (box27654_15_gram6_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_15_gram7_run0 := by decide +kernel

private theorem box27654_15_gram7_run : box27654_15_gram6_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_15_gram7_run0 :=
  box27654_15_gram7_run0_eq

private def box27654_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram7_run0 0 0 1 7 (-112285605544921) false).map Grid.toRows)
private def box27654_15_gram7_left : Option (Grid 12) := box27654_15_gram7_leftRows.map Grid.ofRows
private theorem box27654_15_gram7_left_eq : splitChild? row27654Orientation.signs box27654_15_gram7_run0 0 0 1 7 (-112285605544921) false = box27654_15_gram7_left := by decide +kernel

private def box27654_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram7_run0 0 0 1 7 (-112285605544921) true).map Grid.toRows)
private def box27654_15_gram7_right : Option (Grid 12) := box27654_15_gram7_rightRows.map Grid.ofRows
private theorem box27654_15_gram7_right_eq : splitChild? row27654Orientation.signs box27654_15_gram7_run0 0 0 1 7 (-112285605544921) true = box27654_15_gram7_right := by decide +kernel

private def box27654_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram7_left.bind (run row27654Orientation.signs 22 0x85b78741b541854184908493b1728471987084504350974085b784b7b287b175857154715071974187212170))).map Grid.toRows)
private def box27654_15_gram8_run0 : Option (Grid 12) := box27654_15_gram8_run0Rows.map Grid.ofRows
private theorem box27654_15_gram8_run0_eq : (box27654_15_gram7_left.bind (run row27654Orientation.signs 22 0x85b78741b541854184908493b1728471987084504350974085b784b7b287b175857154715071974187212170)) = box27654_15_gram8_run0 := by decide +kernel

private theorem box27654_15_gram8_run : box27654_15_gram7_left.bind (run row27654Orientation.signs 22 0x85b78741b541854184908493b1728471987084504350974085b784b7b287b175857154715071974187212170) = box27654_15_gram8_run0 :=
  box27654_15_gram8_run0_eq

def box27654_15_gram8 : Tree 12 := .close 22 0x85b78741b541854184908493b1728471987084504350974085b784b7b287b175857154715071974187212170
private theorem box27654_15_gram8_checked : box27654_15_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram8_run (by decide +kernel)

private def box27654_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram7_right.bind (run row27654Orientation.signs 5 0x43509574547150719741))).map Grid.toRows)
private def box27654_15_gram9_run0 : Option (Grid 12) := box27654_15_gram9_run0Rows.map Grid.ofRows
private theorem box27654_15_gram9_run0_eq : (box27654_15_gram7_right.bind (run row27654Orientation.signs 5 0x43509574547150719741)) = box27654_15_gram9_run0 := by decide +kernel

private theorem box27654_15_gram9_run : box27654_15_gram7_right.bind (run row27654Orientation.signs 5 0x43509574547150719741) = box27654_15_gram9_run0 :=
  box27654_15_gram9_run0_eq

private def box27654_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram9_run0 0 0 0 7 (91967496342444) false).map Grid.toRows)
private def box27654_15_gram9_left : Option (Grid 12) := box27654_15_gram9_leftRows.map Grid.ofRows
private theorem box27654_15_gram9_left_eq : splitChild? row27654Orientation.signs box27654_15_gram9_run0 0 0 0 7 (91967496342444) false = box27654_15_gram9_left := by decide +kernel

private def box27654_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram9_run0 0 0 0 7 (91967496342444) true).map Grid.toRows)
private def box27654_15_gram9_right : Option (Grid 12) := box27654_15_gram9_rightRows.map Grid.ofRows
private theorem box27654_15_gram9_right_eq : splitChild? row27654Orientation.signs box27654_15_gram9_run0 0 0 0 7 (91967496342444) true = box27654_15_gram9_right := by decide +kernel

private def box27654_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram9_left.bind (run row27654Orientation.signs 8 0xb072b287872121b7b287b175b9749740))).map Grid.toRows)
private def box27654_15_gram10_run0 : Option (Grid 12) := box27654_15_gram10_run0Rows.map Grid.ofRows
private theorem box27654_15_gram10_run0_eq : (box27654_15_gram9_left.bind (run row27654Orientation.signs 8 0xb072b287872121b7b287b175b9749740)) = box27654_15_gram10_run0 := by decide +kernel

private theorem box27654_15_gram10_run : box27654_15_gram9_left.bind (run row27654Orientation.signs 8 0xb072b287872121b7b287b175b9749740) = box27654_15_gram10_run0 :=
  box27654_15_gram10_run0_eq

private def box27654_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram10_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
private def box27654_15_gram10_left : Option (Grid 12) := box27654_15_gram10_leftRows.map Grid.ofRows
private theorem box27654_15_gram10_left_eq : splitChild? row27654Orientation.signs box27654_15_gram10_run0 0 0 1 7 (-104044682185789) false = box27654_15_gram10_left := by decide +kernel

private def box27654_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram10_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
private def box27654_15_gram10_right : Option (Grid 12) := box27654_15_gram10_rightRows.map Grid.ofRows
private theorem box27654_15_gram10_right_eq : splitChild? row27654Orientation.signs box27654_15_gram10_run0 0 0 1 7 (-104044682185789) true = box27654_15_gram10_right := by decide +kernel

private def box27654_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram10_left.bind (run row27654Orientation.signs 32 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053a8b2b0724371b271b071a451b54195415341b32184909180987032704350b940954021b7b287b175849380725471b0715071b541734187219870b17021707310))).map Grid.toRows)
private def box27654_15_gram11_run0 : Option (Grid 12) := box27654_15_gram11_run0Rows.map Grid.ofRows
private theorem box27654_15_gram11_run0_eq : (box27654_15_gram10_left.bind (run row27654Orientation.signs 32 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053a8b2b0724371b271b071a451b54195415341b32184909180987032704350b940954021b7b287b175849380725471b0715071b541734187219870b17021707310)) = box27654_15_gram11_run0 := by decide +kernel

private def box27654_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram11_run0.bind (run row27654Orientation.signs 16 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053))).map Grid.toRows)
private def box27654_15_gram11_run32 : Option (Grid 12) := box27654_15_gram11_run32Rows.map Grid.ofRows
private theorem box27654_15_gram11_run32_eq : (box27654_15_gram11_run0.bind (run row27654Orientation.signs 16 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053)) = box27654_15_gram11_run32 := by decide +kernel

private theorem box27654_15_gram11_run : box27654_15_gram10_left.bind (run row27654Orientation.signs 48 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053a8b2b0724371b271b071a451b54195415341b32184909180987032704350b940954021b7b287b175849380725471b0715071b541734187219870b17021707310) = box27654_15_gram11_run32 :=
  run_from_eq row27654Orientation.signs 32 16 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053a8b2b0724371b271b071a451b54195415341b32184909180987032704350b940954021b7b287b175849380725471b0715071b541734187219870b17021707310 box27654_15_gram11_run0_eq (box27654_15_gram11_run32_eq)

def box27654_15_gram11 : Tree 12 := .close 48 0xa095a0b45094b0849053408184908450954095ba85ba80b4b0848493b9839053a8b2b0724371b271b071a451b54195415341b32184909180987032704350b940954021b7b287b175849380725471b0715071b541734187219870b17021707310
private theorem box27654_15_gram11_checked : box27654_15_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram11_run (by decide +kernel)

private def box27654_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram10_right.bind (run row27654Orientation.signs 11 0x80b7b084807287908490987097408493b07140719870))).map Grid.toRows)
private def box27654_15_gram12_run0 : Option (Grid 12) := box27654_15_gram12_run0Rows.map Grid.ofRows
private theorem box27654_15_gram12_run0_eq : (box27654_15_gram10_right.bind (run row27654Orientation.signs 11 0x80b7b084807287908490987097408493b07140719870)) = box27654_15_gram12_run0 := by decide +kernel

private theorem box27654_15_gram12_run : box27654_15_gram10_right.bind (run row27654Orientation.signs 11 0x80b7b084807287908490987097408493b07140719870) = box27654_15_gram12_run0 :=
  box27654_15_gram12_run0_eq

def box27654_15_gram12 : Tree 12 := .close 11 0x80b7b084807287908490987097408493b07140719870
private theorem box27654_15_gram12_checked : box27654_15_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram12_run (by decide +kernel)

def box27654_15_gram10 : Tree 12 := .split 8 0xb072b287872121b7b287b175b9749740 1 7 (-104044682185789) box27654_15_gram11 box27654_15_gram12
private theorem box27654_15_gram10_checked : box27654_15_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram10_run box27654_15_gram10_left_eq box27654_15_gram10_right_eq box27654_15_gram11_checked box27654_15_gram12_checked

private def box27654_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram9_right.bind (run row27654Orientation.signs 14 0xb1754350b5409253b072b071954042b7b287b1755071872121707310))).map Grid.toRows)
private def box27654_15_gram13_run0 : Option (Grid 12) := box27654_15_gram13_run0Rows.map Grid.ofRows
private theorem box27654_15_gram13_run0_eq : (box27654_15_gram9_right.bind (run row27654Orientation.signs 14 0xb1754350b5409253b072b071954042b7b287b1755071872121707310)) = box27654_15_gram13_run0 := by decide +kernel

private theorem box27654_15_gram13_run : box27654_15_gram9_right.bind (run row27654Orientation.signs 14 0xb1754350b5409253b072b071954042b7b287b1755071872121707310) = box27654_15_gram13_run0 :=
  box27654_15_gram13_run0_eq

private def box27654_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram13_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
private def box27654_15_gram13_left : Option (Grid 12) := box27654_15_gram13_leftRows.map Grid.ofRows
private theorem box27654_15_gram13_left_eq : splitChild? row27654Orientation.signs box27654_15_gram13_run0 0 0 1 7 (-104044682185789) false = box27654_15_gram13_left := by decide +kernel

private def box27654_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram13_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
private def box27654_15_gram13_right : Option (Grid 12) := box27654_15_gram13_rightRows.map Grid.ofRows
private theorem box27654_15_gram13_right_eq : splitChild? row27654Orientation.signs box27654_15_gram13_run0 0 0 1 7 (-104044682185789) true = box27654_15_gram13_right := by decide +kernel

private def box27654_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram13_left.bind (run row27654Orientation.signs 15 0x10baa0959053b0715341504140319540b175547143715071b541b1707310))).map Grid.toRows)
private def box27654_15_gram14_run0 : Option (Grid 12) := box27654_15_gram14_run0Rows.map Grid.ofRows
private theorem box27654_15_gram14_run0_eq : (box27654_15_gram13_left.bind (run row27654Orientation.signs 15 0x10baa0959053b0715341504140319540b175547143715071b541b1707310)) = box27654_15_gram14_run0 := by decide +kernel

private theorem box27654_15_gram14_run : box27654_15_gram13_left.bind (run row27654Orientation.signs 15 0x10baa0959053b0715341504140319540b175547143715071b541b1707310) = box27654_15_gram14_run0 :=
  box27654_15_gram14_run0_eq

def box27654_15_gram14 : Tree 12 := .close 15 0x10baa0959053b0715341504140319540b175547143715071b541b1707310
private theorem box27654_15_gram14_checked : box27654_15_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram14_run (by decide +kernel)

private def box27654_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram13_right.bind (run row27654Orientation.signs 32 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b28790538072874184909840807284718741872184b0849098709740b54095409053b071954021b7b175849390539852853284324371534132704350b54095405471b071507197417341))).map Grid.toRows)
private def box27654_15_gram15_run0 : Option (Grid 12) := box27654_15_gram15_run0Rows.map Grid.ofRows
private theorem box27654_15_gram15_run0_eq : (box27654_15_gram13_right.bind (run row27654Orientation.signs 32 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b28790538072874184909840807284718741872184b0849098709740b54095409053b071954021b7b175849390539852853284324371534132704350b54095405471b071507197417341)) = box27654_15_gram15_run0 := by decide +kernel

private def box27654_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram15_run0.bind (run row27654Orientation.signs 32 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b2879053807287418490))).map Grid.toRows)
private def box27654_15_gram15_run32 : Option (Grid 12) := box27654_15_gram15_run32Rows.map Grid.ofRows
private theorem box27654_15_gram15_run32_eq : (box27654_15_gram15_run0.bind (run row27654Orientation.signs 32 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b2879053807287418490)) = box27654_15_gram15_run32 := by decide +kernel

private theorem box27654_15_gram15_run : box27654_15_gram13_right.bind (run row27654Orientation.signs 64 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b28790538072874184909840807284718741872184b0849098709740b54095409053b071954021b7b175849390539852853284324371534132704350b54095405471b071507197417341) = box27654_15_gram15_run32 :=
  run_from_eq row27654Orientation.signs 32 32 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b28790538072874184909840807284718741872184b0849098709740b54095409053b071954021b7b175849390539852853284324371534132704350b54095405471b071507197417341 box27654_15_gram15_run0_eq (box27654_15_gram15_run32_eq)

def box27654_15_gram15 : Tree 12 := .close 64 0x8072874184909840813080b7b0849053b07280728741849095809840954085b780b7b287b084b07280728471874187218490984021b7b28790538072874184909840807284718741872184b0849098709740b54095409053b071954021b7b175849390539852853284324371534132704350b54095405471b071507197417341
private theorem box27654_15_gram15_checked : box27654_15_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram15_run (by decide +kernel)

def box27654_15_gram13 : Tree 12 := .split 14 0xb1754350b5409253b072b071954042b7b287b1755071872121707310 1 7 (-104044682185789) box27654_15_gram14 box27654_15_gram15
private theorem box27654_15_gram13_checked : box27654_15_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram13_run box27654_15_gram13_left_eq box27654_15_gram13_right_eq box27654_15_gram14_checked box27654_15_gram15_checked

def box27654_15_gram9 : Tree 12 := .split 5 0x43509574547150719741 0 7 (91967496342444) box27654_15_gram10 box27654_15_gram13
private theorem box27654_15_gram9_checked : box27654_15_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram9_run box27654_15_gram9_left_eq box27654_15_gram9_right_eq box27654_15_gram10_checked box27654_15_gram13_checked

def box27654_15_gram7 : Tree 12 := .split 2 0x91808072 1 7 (-112285605544921) box27654_15_gram8 box27654_15_gram9
private theorem box27654_15_gram7_checked : box27654_15_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram7_run box27654_15_gram7_left_eq box27654_15_gram7_right_eq box27654_15_gram8_checked box27654_15_gram9_checked

private def box27654_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram6_right.bind (run row27654Orientation.signs 4 0x42b7b28787212170))).map Grid.toRows)
private def box27654_15_gram16_run0 : Option (Grid 12) := box27654_15_gram16_run0Rows.map Grid.ofRows
private theorem box27654_15_gram16_run0_eq : (box27654_15_gram6_right.bind (run row27654Orientation.signs 4 0x42b7b28787212170)) = box27654_15_gram16_run0 := by decide +kernel

private theorem box27654_15_gram16_run : box27654_15_gram6_right.bind (run row27654Orientation.signs 4 0x42b7b28787212170) = box27654_15_gram16_run0 :=
  box27654_15_gram16_run0_eq

private def box27654_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram16_run0 0 0 1 7 (-112285605544921) false).map Grid.toRows)
private def box27654_15_gram16_left : Option (Grid 12) := box27654_15_gram16_leftRows.map Grid.ofRows
private theorem box27654_15_gram16_left_eq : splitChild? row27654Orientation.signs box27654_15_gram16_run0 0 0 1 7 (-112285605544921) false = box27654_15_gram16_left := by decide +kernel

private def box27654_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram16_run0 0 0 1 7 (-112285605544921) true).map Grid.toRows)
private def box27654_15_gram16_right : Option (Grid 12) := box27654_15_gram16_rightRows.map Grid.ofRows
private theorem box27654_15_gram16_right_eq : splitChild? row27654Orientation.signs box27654_15_gram16_run0 0 0 1 7 (-112285605544921) true = box27654_15_gram16_right := by decide +kernel

private def box27654_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram16_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram17_run0 : Option (Grid 12) := box27654_15_gram17_run0Rows.map Grid.ofRows
private theorem box27654_15_gram17_run0_eq : (box27654_15_gram16_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram17_run0 := by decide +kernel

private theorem box27654_15_gram17_run : box27654_15_gram16_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram17_run0 :=
  box27654_15_gram17_run0_eq

def box27654_15_gram17 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram17_checked : box27654_15_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram17_run (by decide +kernel)

private def box27654_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram16_right.bind (run row27654Orientation.signs 4 0x9540435054715071))).map Grid.toRows)
private def box27654_15_gram18_run0 : Option (Grid 12) := box27654_15_gram18_run0Rows.map Grid.ofRows
private theorem box27654_15_gram18_run0_eq : (box27654_15_gram16_right.bind (run row27654Orientation.signs 4 0x9540435054715071)) = box27654_15_gram18_run0 := by decide +kernel

private theorem box27654_15_gram18_run : box27654_15_gram16_right.bind (run row27654Orientation.signs 4 0x9540435054715071) = box27654_15_gram18_run0 :=
  box27654_15_gram18_run0_eq

private def box27654_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram18_run0 0 0 0 7 (111256788181220) false).map Grid.toRows)
private def box27654_15_gram18_left : Option (Grid 12) := box27654_15_gram18_leftRows.map Grid.ofRows
private theorem box27654_15_gram18_left_eq : splitChild? row27654Orientation.signs box27654_15_gram18_run0 0 0 0 7 (111256788181220) false = box27654_15_gram18_left := by decide +kernel

private def box27654_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram18_run0 0 0 0 7 (111256788181220) true).map Grid.toRows)
private def box27654_15_gram18_right : Option (Grid 12) := box27654_15_gram18_rightRows.map Grid.ofRows
private theorem box27654_15_gram18_right_eq : splitChild? row27654Orientation.signs box27654_15_gram18_run0 0 0 0 7 (111256788181220) true = box27654_15_gram18_right := by decide +kernel

private def box27654_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram18_left.bind (run row27654Orientation.signs 20 0xb5419840b1758493b541b1709840b175b07298528471925380728532843243718721327021707310))).map Grid.toRows)
private def box27654_15_gram19_run0 : Option (Grid 12) := box27654_15_gram19_run0Rows.map Grid.ofRows
private theorem box27654_15_gram19_run0_eq : (box27654_15_gram18_left.bind (run row27654Orientation.signs 20 0xb5419840b1758493b541b1709840b175b07298528471925380728532843243718721327021707310)) = box27654_15_gram19_run0 := by decide +kernel

private theorem box27654_15_gram19_run : box27654_15_gram18_left.bind (run row27654Orientation.signs 20 0xb5419840b1758493b541b1709840b175b07298528471925380728532843243718721327021707310) = box27654_15_gram19_run0 :=
  box27654_15_gram19_run0_eq

private def box27654_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram19_run0 0 0 1 7 (-104044682185789) false).map Grid.toRows)
private def box27654_15_gram19_left : Option (Grid 12) := box27654_15_gram19_leftRows.map Grid.ofRows
private theorem box27654_15_gram19_left_eq : splitChild? row27654Orientation.signs box27654_15_gram19_run0 0 0 1 7 (-104044682185789) false = box27654_15_gram19_left := by decide +kernel

private def box27654_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram19_run0 0 0 1 7 (-104044682185789) true).map Grid.toRows)
private def box27654_15_gram19_right : Option (Grid 12) := box27654_15_gram19_rightRows.map Grid.ofRows
private theorem box27654_15_gram19_right_eq : splitChild? row27654Orientation.signs box27654_15_gram19_run0 0 0 1 7 (-104044682185789) true = box27654_15_gram19_right := by decide +kernel

private def box27654_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram19_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram20_run0 : Option (Grid 12) := box27654_15_gram20_run0Rows.map Grid.ofRows
private theorem box27654_15_gram20_run0_eq : (box27654_15_gram19_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram20_run0 := by decide +kernel

private theorem box27654_15_gram20_run : box27654_15_gram19_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram20_run0 :=
  box27654_15_gram20_run0_eq

def box27654_15_gram20 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram20_checked : box27654_15_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram20_run (by decide +kernel)

private def box27654_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram19_right.bind (run row27654Orientation.signs 14 0x90b8b9a5b940b5409540b0a5a095b9835471b0715071b32132707310))).map Grid.toRows)
private def box27654_15_gram21_run0 : Option (Grid 12) := box27654_15_gram21_run0Rows.map Grid.ofRows
private theorem box27654_15_gram21_run0_eq : (box27654_15_gram19_right.bind (run row27654Orientation.signs 14 0x90b8b9a5b940b5409540b0a5a095b9835471b0715071b32132707310)) = box27654_15_gram21_run0 := by decide +kernel

private theorem box27654_15_gram21_run : box27654_15_gram19_right.bind (run row27654Orientation.signs 14 0x90b8b9a5b940b5409540b0a5a095b9835471b0715071b32132707310) = box27654_15_gram21_run0 :=
  box27654_15_gram21_run0_eq

def box27654_15_gram21 : Tree 12 := .close 14 0x90b8b9a5b940b5409540b0a5a095b9835471b0715071b32132707310
private theorem box27654_15_gram21_checked : box27654_15_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram21_run (by decide +kernel)

def box27654_15_gram19 : Tree 12 := .split 20 0xb5419840b1758493b541b1709840b175b07298528471925380728532843243718721327021707310 1 7 (-104044682185789) box27654_15_gram20 box27654_15_gram21
private theorem box27654_15_gram19_checked : box27654_15_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram19_run box27654_15_gram19_left_eq box27654_15_gram19_right_eq box27654_15_gram20_checked box27654_15_gram21_checked

private def box27654_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram18_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_15_gram22_run0 : Option (Grid 12) := box27654_15_gram22_run0Rows.map Grid.ofRows
private theorem box27654_15_gram22_run0_eq : (box27654_15_gram18_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_15_gram22_run0 := by decide +kernel

private theorem box27654_15_gram22_run : box27654_15_gram18_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_15_gram22_run0 :=
  box27654_15_gram22_run0_eq

def box27654_15_gram22 : Tree 12 := .close 1 0x7210
private theorem box27654_15_gram22_checked : box27654_15_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram22_run (by decide +kernel)

def box27654_15_gram18 : Tree 12 := .split 4 0x9540435054715071 0 7 (111256788181220) box27654_15_gram19 box27654_15_gram22
private theorem box27654_15_gram18_checked : box27654_15_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram18_run box27654_15_gram18_left_eq box27654_15_gram18_right_eq box27654_15_gram19_checked box27654_15_gram22_checked

def box27654_15_gram16 : Tree 12 := .split 4 0x42b7b28787212170 1 7 (-112285605544921) box27654_15_gram17 box27654_15_gram18
private theorem box27654_15_gram16_checked : box27654_15_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram16_run box27654_15_gram16_left_eq box27654_15_gram16_right_eq box27654_15_gram17_checked box27654_15_gram18_checked

def box27654_15_gram6 : Tree 12 := .split 2 0x95415471 0 7 (101612142261832) box27654_15_gram7 box27654_15_gram16
private theorem box27654_15_gram6_checked : box27654_15_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram6_run box27654_15_gram6_left_eq box27654_15_gram6_right_eq box27654_15_gram7_checked box27654_15_gram16_checked

def box27654_15_gram4 : Tree 12 := .split 0 0x0 1 7 (-128767452263185) box27654_15_gram5 box27654_15_gram6
private theorem box27654_15_gram4_checked : box27654_15_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram4_run box27654_15_gram4_left_eq box27654_15_gram4_right_eq box27654_15_gram5_checked box27654_15_gram6_checked

def box27654_15_gram2 : Tree 12 := .split 0 0x0 0 7 (82322850423057) box27654_15_gram3 box27654_15_gram4
theorem box27654_15_gram2_checked : box27654_15_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram2_run box27654_15_gram2_left_eq box27654_15_gram2_right_eq box27654_15_gram3_checked box27654_15_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
