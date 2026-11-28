module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12.Bounds

/-! # Gram checks for row 27654 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_12_gram2_run : box27654_12_gram1_left.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram1_left :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram1_left

private def box27654_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram1_left 0 0 0 7 (77383552155673) false).map Grid.toRows)
private def box27654_12_gram2_left : Option (Grid 12) := box27654_12_gram2_leftRows.map Grid.ofRows
private theorem box27654_12_gram2_left_eq : splitChild? row27654Orientation.signs box27654_12_gram1_left 0 0 0 7 (77383552155673) false = box27654_12_gram2_left := by decide +kernel

private def box27654_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram1_left 0 0 0 7 (77383552155673) true).map Grid.toRows)
private def box27654_12_gram2_right : Option (Grid 12) := box27654_12_gram2_rightRows.map Grid.ofRows
private theorem box27654_12_gram2_right_eq : splitChild? row27654Orientation.signs box27654_12_gram1_left 0 0 0 7 (77383552155673) true = box27654_12_gram2_right := by decide +kernel

private def box27654_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram2_left.bind (run row27654Orientation.signs 25 0x807440818751854184905480847085b781937182807287908490918098709740917484939741502197809180983087208072))).map Grid.toRows)
private def box27654_12_gram3_run0 : Option (Grid 12) := box27654_12_gram3_run0Rows.map Grid.ofRows
private theorem box27654_12_gram3_run0_eq : (box27654_12_gram2_left.bind (run row27654Orientation.signs 25 0x807440818751854184905480847085b781937182807287908490918098709740917484939741502197809180983087208072)) = box27654_12_gram3_run0 := by decide +kernel

private theorem box27654_12_gram3_run : box27654_12_gram2_left.bind (run row27654Orientation.signs 25 0x807440818751854184905480847085b781937182807287908490918098709740917484939741502197809180983087208072) = box27654_12_gram3_run0 :=
  box27654_12_gram3_run0_eq

def box27654_12_gram3 : Tree 12 := .close 25 0x807440818751854184905480847085b781937182807287908490918098709740917484939741502197809180983087208072
private theorem box27654_12_gram3_checked : box27654_12_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram3_run (by decide +kernel)

private theorem box27654_12_gram4_run : box27654_12_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram2_right

private def box27654_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram2_right 0 0 1 7 (-133108425894682) false).map Grid.toRows)
private def box27654_12_gram4_left : Option (Grid 12) := box27654_12_gram4_leftRows.map Grid.ofRows
private theorem box27654_12_gram4_left_eq : splitChild? row27654Orientation.signs box27654_12_gram2_right 0 0 1 7 (-133108425894682) false = box27654_12_gram4_left := by decide +kernel

private def box27654_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram2_right 0 0 1 7 (-133108425894682) true).map Grid.toRows)
private def box27654_12_gram4_right : Option (Grid 12) := box27654_12_gram4_rightRows.map Grid.ofRows
private theorem box27654_12_gram4_right_eq : splitChild? row27654Orientation.signs box27654_12_gram2_right 0 0 1 7 (-133108425894682) true = box27654_12_gram4_right := by decide +kernel

private def box27654_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_12_gram5_run0 : Option (Grid 12) := box27654_12_gram5_run0Rows.map Grid.ofRows
private theorem box27654_12_gram5_run0_eq : (box27654_12_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_12_gram5_run0 := by decide +kernel

private theorem box27654_12_gram5_run : box27654_12_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_12_gram5_run0 :=
  box27654_12_gram5_run0_eq

def box27654_12_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_12_gram5_checked : box27654_12_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram5_run (by decide +kernel)

private def box27654_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_12_gram6_run0 : Option (Grid 12) := box27654_12_gram6_run0Rows.map Grid.ofRows
private theorem box27654_12_gram6_run0_eq : (box27654_12_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_12_gram6_run0 := by decide +kernel

private theorem box27654_12_gram6_run : box27654_12_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_12_gram6_run0 :=
  box27654_12_gram6_run0_eq

private def box27654_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram6_run0 0 0 0 7 (97961261406468) false).map Grid.toRows)
private def box27654_12_gram6_left : Option (Grid 12) := box27654_12_gram6_leftRows.map Grid.ofRows
private theorem box27654_12_gram6_left_eq : splitChild? row27654Orientation.signs box27654_12_gram6_run0 0 0 0 7 (97961261406468) false = box27654_12_gram6_left := by decide +kernel

private def box27654_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram6_run0 0 0 0 7 (97961261406468) true).map Grid.toRows)
private def box27654_12_gram6_right : Option (Grid 12) := box27654_12_gram6_rightRows.map Grid.ofRows
private theorem box27654_12_gram6_right_eq : splitChild? row27654Orientation.signs box27654_12_gram6_run0 0 0 0 7 (97961261406468) true = box27654_12_gram6_right := by decide +kernel

private def box27654_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram6_left.bind (run row27654Orientation.signs 2 0x91808072))).map Grid.toRows)
private def box27654_12_gram7_run0 : Option (Grid 12) := box27654_12_gram7_run0Rows.map Grid.ofRows
private theorem box27654_12_gram7_run0_eq : (box27654_12_gram6_left.bind (run row27654Orientation.signs 2 0x91808072)) = box27654_12_gram7_run0 := by decide +kernel

private theorem box27654_12_gram7_run : box27654_12_gram6_left.bind (run row27654Orientation.signs 2 0x91808072) = box27654_12_gram7_run0 :=
  box27654_12_gram7_run0_eq

private def box27654_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram7_run0 0 0 1 7 (-115355048492978) false).map Grid.toRows)
private def box27654_12_gram7_left : Option (Grid 12) := box27654_12_gram7_leftRows.map Grid.ofRows
private theorem box27654_12_gram7_left_eq : splitChild? row27654Orientation.signs box27654_12_gram7_run0 0 0 1 7 (-115355048492978) false = box27654_12_gram7_left := by decide +kernel

private def box27654_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram7_run0 0 0 1 7 (-115355048492978) true).map Grid.toRows)
private def box27654_12_gram7_right : Option (Grid 12) := box27654_12_gram7_rightRows.map Grid.ofRows
private theorem box27654_12_gram7_right_eq : splitChild? row27654Orientation.signs box27654_12_gram7_run0 0 0 1 7 (-115355048492978) true = box27654_12_gram7_right := by decide +kernel

private def box27654_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram7_left.bind (run row27654Orientation.signs 32 0xa0949053a4b1a4514051534195a09580b17098504350a1509540854085ba50a9a0b4b0a48493a8b2b271b071a451a170a095b175a094b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170))).map Grid.toRows)
private def box27654_12_gram8_run0 : Option (Grid 12) := box27654_12_gram8_run0Rows.map Grid.ofRows
private theorem box27654_12_gram8_run0_eq : (box27654_12_gram7_left.bind (run row27654Orientation.signs 32 0xa0949053a4b1a4514051534195a09580b17098504350a1509540854085ba50a9a0b4b0a48493a8b2b271b071a451a170a095b175a094b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170)) = box27654_12_gram8_run0 := by decide +kernel

private def box27654_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram8_run0.bind (run row27654Orientation.signs 13 0xa0949053a4b1a4514051534195a09580b17098504350a1509540))).map Grid.toRows)
private def box27654_12_gram8_run32 : Option (Grid 12) := box27654_12_gram8_run32Rows.map Grid.ofRows
private theorem box27654_12_gram8_run32_eq : (box27654_12_gram8_run0.bind (run row27654Orientation.signs 13 0xa0949053a4b1a4514051534195a09580b17098504350a1509540)) = box27654_12_gram8_run32 := by decide +kernel

private theorem box27654_12_gram8_run : box27654_12_gram7_left.bind (run row27654Orientation.signs 45 0xa0949053a4b1a4514051534195a09580b17098504350a1509540854085ba50a9a0b4b0a48493a8b2b271b071a451a170a095b175a094b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170) = box27654_12_gram8_run32 :=
  run_from_eq row27654Orientation.signs 32 13 0xa0949053a4b1a4514051534195a09580b17098504350a1509540854085ba50a9a0b4b0a48493a8b2b271b071a451a170a095b175a094b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170 box27654_12_gram8_run0_eq (box27654_12_gram8_run32_eq)

def box27654_12_gram8 : Tree 12 := .close 45 0xa0949053a4b1a4514051534195a09580b17098504350a1509540854085ba50a9a0b4b0a48493a8b2b271b071a451a170a095b175a094b542a45142515041987043509740954042b721b7b287b175a17554715071974187212170
private theorem box27654_12_gram8_checked : box27654_12_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram8_run (by decide +kernel)

private def box27654_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram7_right.bind (run row27654Orientation.signs 3 0x847154719741))).map Grid.toRows)
private def box27654_12_gram9_run0 : Option (Grid 12) := box27654_12_gram9_run0Rows.map Grid.ofRows
private theorem box27654_12_gram9_run0_eq : (box27654_12_gram7_right.bind (run row27654Orientation.signs 3 0x847154719741)) = box27654_12_gram9_run0 := by decide +kernel

private theorem box27654_12_gram9_run : box27654_12_gram7_right.bind (run row27654Orientation.signs 3 0x847154719741) = box27654_12_gram9_run0 :=
  box27654_12_gram9_run0_eq

private def box27654_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram9_run0 0 0 0 7 (87672406781070) false).map Grid.toRows)
private def box27654_12_gram9_left : Option (Grid 12) := box27654_12_gram9_leftRows.map Grid.ofRows
private theorem box27654_12_gram9_left_eq : splitChild? row27654Orientation.signs box27654_12_gram9_run0 0 0 0 7 (87672406781070) false = box27654_12_gram9_left := by decide +kernel

private def box27654_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram9_run0 0 0 0 7 (87672406781070) true).map Grid.toRows)
private def box27654_12_gram9_right : Option (Grid 12) := box27654_12_gram9_rightRows.map Grid.ofRows
private theorem box27654_12_gram9_right_eq : splitChild? row27654Orientation.signs box27654_12_gram9_run0 0 0 0 7 (87672406781070) true = box27654_12_gram9_right := by decide +kernel

private def box27654_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram9_left.bind (run row27654Orientation.signs 23 0x80b7b08484b084758593b072b071879084909870872085b7b287b175807295418790918098708720807287909740))).map Grid.toRows)
private def box27654_12_gram10_run0 : Option (Grid 12) := box27654_12_gram10_run0Rows.map Grid.ofRows
private theorem box27654_12_gram10_run0_eq : (box27654_12_gram9_left.bind (run row27654Orientation.signs 23 0x80b7b08484b084758593b072b071879084909870872085b7b287b175807295418790918098708720807287909740)) = box27654_12_gram10_run0 := by decide +kernel

private theorem box27654_12_gram10_run : box27654_12_gram9_left.bind (run row27654Orientation.signs 23 0x80b7b08484b084758593b072b071879084909870872085b7b287b175807295418790918098708720807287909740) = box27654_12_gram10_run0 :=
  box27654_12_gram10_run0_eq

def box27654_12_gram10 : Tree 12 := .close 23 0x80b7b08484b084758593b072b071879084909870872085b7b287b175807295418790918098708720807287909740
private theorem box27654_12_gram10_checked : box27654_12_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram10_run (by decide +kernel)

private def box27654_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram9_right.bind (run row27654Orientation.signs 12 0xb175b5409253b0724350954085b742b7b287507187212170))).map Grid.toRows)
private def box27654_12_gram11_run0 : Option (Grid 12) := box27654_12_gram11_run0Rows.map Grid.ofRows
private theorem box27654_12_gram11_run0_eq : (box27654_12_gram9_right.bind (run row27654Orientation.signs 12 0xb175b5409253b0724350954085b742b7b287507187212170)) = box27654_12_gram11_run0 := by decide +kernel

private theorem box27654_12_gram11_run : box27654_12_gram9_right.bind (run row27654Orientation.signs 12 0xb175b5409253b0724350954085b742b7b287507187212170) = box27654_12_gram11_run0 :=
  box27654_12_gram11_run0_eq

private def box27654_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram11_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
private def box27654_12_gram11_left : Option (Grid 12) := box27654_12_gram11_leftRows.map Grid.ofRows
private theorem box27654_12_gram11_left_eq : splitChild? row27654Orientation.signs box27654_12_gram11_run0 0 0 1 7 (-106478359792126) false = box27654_12_gram11_left := by decide +kernel

private def box27654_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram11_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
private def box27654_12_gram11_right : Option (Grid 12) := box27654_12_gram11_rightRows.map Grid.ofRows
private theorem box27654_12_gram11_right_eq : splitChild? row27654Orientation.signs box27654_12_gram11_run0 0 0 1 7 (-106478359792126) true = box27654_12_gram11_right := by decide +kernel

private def box27654_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram11_left.bind (run row27654Orientation.signs 26 0x985398529580954085b787415341504184b085908490987092709740b5408493843254714371b071507197417341872132707310))).map Grid.toRows)
private def box27654_12_gram12_run0 : Option (Grid 12) := box27654_12_gram12_run0Rows.map Grid.ofRows
private theorem box27654_12_gram12_run0_eq : (box27654_12_gram11_left.bind (run row27654Orientation.signs 26 0x985398529580954085b787415341504184b085908490987092709740b5408493843254714371b071507197417341872132707310)) = box27654_12_gram12_run0 := by decide +kernel

private theorem box27654_12_gram12_run : box27654_12_gram11_left.bind (run row27654Orientation.signs 26 0x985398529580954085b787415341504184b085908490987092709740b5408493843254714371b071507197417341872132707310) = box27654_12_gram12_run0 :=
  box27654_12_gram12_run0_eq

def box27654_12_gram12 : Tree 12 := .close 26 0x985398529580954085b787415341504184b085908490987092709740b5408493843254714371b071507197417341872132707310
private theorem box27654_12_gram12_checked : box27654_12_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram12_run (by decide +kernel)

private def box27654_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram11_right.bind (run row27654Orientation.signs 15 0x85baa8b2b271b17584939852734153414350b54095405471b07150719741))).map Grid.toRows)
private def box27654_12_gram13_run0 : Option (Grid 12) := box27654_12_gram13_run0Rows.map Grid.ofRows
private theorem box27654_12_gram13_run0_eq : (box27654_12_gram11_right.bind (run row27654Orientation.signs 15 0x85baa8b2b271b17584939852734153414350b54095405471b07150719741)) = box27654_12_gram13_run0 := by decide +kernel

private theorem box27654_12_gram13_run : box27654_12_gram11_right.bind (run row27654Orientation.signs 15 0x85baa8b2b271b17584939852734153414350b54095405471b07150719741) = box27654_12_gram13_run0 :=
  box27654_12_gram13_run0_eq

private def box27654_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram13_run0 0 0 0 7 (92816834093769) false).map Grid.toRows)
private def box27654_12_gram13_left : Option (Grid 12) := box27654_12_gram13_leftRows.map Grid.ofRows
private theorem box27654_12_gram13_left_eq : splitChild? row27654Orientation.signs box27654_12_gram13_run0 0 0 0 7 (92816834093769) false = box27654_12_gram13_left := by decide +kernel

private def box27654_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram13_run0 0 0 0 7 (92816834093769) true).map Grid.toRows)
private def box27654_12_gram13_right : Option (Grid 12) := box27654_12_gram13_rightRows.map Grid.ofRows
private theorem box27654_12_gram13_right_eq : splitChild? row27654Orientation.signs box27654_12_gram13_run0 0 0 0 7 (92816834093769) true = box27654_12_gram13_right := by decide +kernel

private def box27654_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram13_left.bind (run row27654Orientation.signs 29 0x8541849098708470817087408130872085b780b780b4b0848072874184b08490b54084758593b072807284324371b07187909870327097407310))).map Grid.toRows)
private def box27654_12_gram14_run0 : Option (Grid 12) := box27654_12_gram14_run0Rows.map Grid.ofRows
private theorem box27654_12_gram14_run0_eq : (box27654_12_gram13_left.bind (run row27654Orientation.signs 29 0x8541849098708470817087408130872085b780b780b4b0848072874184b08490b54084758593b072807284324371b07187909870327097407310)) = box27654_12_gram14_run0 := by decide +kernel

private theorem box27654_12_gram14_run : box27654_12_gram13_left.bind (run row27654Orientation.signs 29 0x8541849098708470817087408130872085b780b780b4b0848072874184b08490b54084758593b072807284324371b07187909870327097407310) = box27654_12_gram14_run0 :=
  box27654_12_gram14_run0_eq

def box27654_12_gram14 : Tree 12 := .close 29 0x8541849098708470817087408130872085b780b780b4b0848072874184b08490b54084758593b072807284324371b07187909870327097407310
private theorem box27654_12_gram14_checked : box27654_12_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram14_run (by decide +kernel)

private def box27654_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram13_right.bind (run row27654Orientation.signs 32 0x8541849098708130872085b780b780b4b0849053b0728072874184909840b540954080b7b287b0849053807284718741534184b084909870905384324371b071507187213270217097407310))).map Grid.toRows)
private def box27654_12_gram15_run0 : Option (Grid 12) := box27654_12_gram15_run0Rows.map Grid.ofRows
private theorem box27654_12_gram15_run0_eq : (box27654_12_gram13_right.bind (run row27654Orientation.signs 32 0x8541849098708130872085b780b780b4b0849053b0728072874184909840b540954080b7b287b0849053807284718741534184b084909870905384324371b071507187213270217097407310)) = box27654_12_gram15_run0 := by decide +kernel

private def box27654_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram15_run0.bind (run row27654Orientation.signs 6 0x8541849098708130872085b7))).map Grid.toRows)
private def box27654_12_gram15_run32 : Option (Grid 12) := box27654_12_gram15_run32Rows.map Grid.ofRows
private theorem box27654_12_gram15_run32_eq : (box27654_12_gram15_run0.bind (run row27654Orientation.signs 6 0x8541849098708130872085b7)) = box27654_12_gram15_run32 := by decide +kernel

private theorem box27654_12_gram15_run : box27654_12_gram13_right.bind (run row27654Orientation.signs 38 0x8541849098708130872085b780b780b4b0849053b0728072874184909840b540954080b7b287b0849053807284718741534184b084909870905384324371b071507187213270217097407310) = box27654_12_gram15_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x8541849098708130872085b780b780b4b0849053b0728072874184909840b540954080b7b287b0849053807284718741534184b084909870905384324371b071507187213270217097407310 box27654_12_gram15_run0_eq (box27654_12_gram15_run32_eq)

def box27654_12_gram15 : Tree 12 := .close 38 0x8541849098708130872085b780b780b4b0849053b0728072874184909840b540954080b7b287b0849053807284718741534184b084909870905384324371b071507187213270217097407310
private theorem box27654_12_gram15_checked : box27654_12_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram15_run (by decide +kernel)

def box27654_12_gram13 : Tree 12 := .split 15 0x85baa8b2b271b17584939852734153414350b54095405471b07150719741 0 7 (92816834093769) box27654_12_gram14 box27654_12_gram15
private theorem box27654_12_gram13_checked : box27654_12_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram13_run box27654_12_gram13_left_eq box27654_12_gram13_right_eq box27654_12_gram14_checked box27654_12_gram15_checked

def box27654_12_gram11 : Tree 12 := .split 12 0xb175b5409253b0724350954085b742b7b287507187212170 1 7 (-106478359792126) box27654_12_gram12 box27654_12_gram13
private theorem box27654_12_gram11_checked : box27654_12_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram11_run box27654_12_gram11_left_eq box27654_12_gram11_right_eq box27654_12_gram12_checked box27654_12_gram13_checked

def box27654_12_gram9 : Tree 12 := .split 3 0x847154719741 0 7 (87672406781070) box27654_12_gram10 box27654_12_gram11
private theorem box27654_12_gram9_checked : box27654_12_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram9_run box27654_12_gram9_left_eq box27654_12_gram9_right_eq box27654_12_gram10_checked box27654_12_gram11_checked

def box27654_12_gram7 : Tree 12 := .split 2 0x91808072 1 7 (-115355048492978) box27654_12_gram8 box27654_12_gram9
private theorem box27654_12_gram7_checked : box27654_12_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram7_run box27654_12_gram7_left_eq box27654_12_gram7_right_eq box27654_12_gram8_checked box27654_12_gram9_checked

private theorem box27654_12_gram16_run : box27654_12_gram6_right.bind (run row27654Orientation.signs 0 0x0) = box27654_12_gram6_right :=
  run_from_zero row27654Orientation.signs 0 box27654_12_gram6_right

private def box27654_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram6_right 0 0 1 7 (-115355048492978) false).map Grid.toRows)
private def box27654_12_gram16_left : Option (Grid 12) := box27654_12_gram16_leftRows.map Grid.ofRows
private theorem box27654_12_gram16_left_eq : splitChild? row27654Orientation.signs box27654_12_gram6_right 0 0 1 7 (-115355048492978) false = box27654_12_gram16_left := by decide +kernel

private def box27654_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram6_right 0 0 1 7 (-115355048492978) true).map Grid.toRows)
private def box27654_12_gram16_right : Option (Grid 12) := box27654_12_gram16_rightRows.map Grid.ofRows
private theorem box27654_12_gram16_right_eq : splitChild? row27654Orientation.signs box27654_12_gram6_right 0 0 1 7 (-115355048492978) true = box27654_12_gram16_right := by decide +kernel

private def box27654_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram16_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_12_gram17_run0 : Option (Grid 12) := box27654_12_gram17_run0Rows.map Grid.ofRows
private theorem box27654_12_gram17_run0_eq : (box27654_12_gram16_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_12_gram17_run0 := by decide +kernel

private theorem box27654_12_gram17_run : box27654_12_gram16_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_12_gram17_run0 :=
  box27654_12_gram17_run0_eq

def box27654_12_gram17 : Tree 12 := .close 1 0x7210
private theorem box27654_12_gram17_checked : box27654_12_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram17_run (by decide +kernel)

private def box27654_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram16_right.bind (run row27654Orientation.signs 4 0x7341435095405071))).map Grid.toRows)
private def box27654_12_gram18_run0 : Option (Grid 12) := box27654_12_gram18_run0Rows.map Grid.ofRows
private theorem box27654_12_gram18_run0_eq : (box27654_12_gram16_right.bind (run row27654Orientation.signs 4 0x7341435095405071)) = box27654_12_gram18_run0 := by decide +kernel

private theorem box27654_12_gram18_run : box27654_12_gram16_right.bind (run row27654Orientation.signs 4 0x7341435095405071) = box27654_12_gram18_run0 :=
  box27654_12_gram18_run0_eq

private def box27654_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram18_run0 0 0 0 7 (108250116031866) false).map Grid.toRows)
private def box27654_12_gram18_left : Option (Grid 12) := box27654_12_gram18_leftRows.map Grid.ofRows
private theorem box27654_12_gram18_left_eq : splitChild? row27654Orientation.signs box27654_12_gram18_run0 0 0 0 7 (108250116031866) false = box27654_12_gram18_left := by decide +kernel

private def box27654_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram18_run0 0 0 0 7 (108250116031866) true).map Grid.toRows)
private def box27654_12_gram18_right : Option (Grid 12) := box27654_12_gram18_rightRows.map Grid.ofRows
private theorem box27654_12_gram18_right_eq : splitChild? row27654Orientation.signs box27654_12_gram18_run0 0 0 0 7 (108250116031866) true = box27654_12_gram18_right := by decide +kernel

private def box27654_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram18_left.bind (run row27654Orientation.signs 9 0xb07242b7b287925380728721327021707310))).map Grid.toRows)
private def box27654_12_gram19_run0 : Option (Grid 12) := box27654_12_gram19_run0Rows.map Grid.ofRows
private theorem box27654_12_gram19_run0_eq : (box27654_12_gram18_left.bind (run row27654Orientation.signs 9 0xb07242b7b287925380728721327021707310)) = box27654_12_gram19_run0 := by decide +kernel

private theorem box27654_12_gram19_run : box27654_12_gram18_left.bind (run row27654Orientation.signs 9 0xb07242b7b287925380728721327021707310) = box27654_12_gram19_run0 :=
  box27654_12_gram19_run0_eq

private def box27654_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram19_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
private def box27654_12_gram19_left : Option (Grid 12) := box27654_12_gram19_leftRows.map Grid.ofRows
private theorem box27654_12_gram19_left_eq : splitChild? row27654Orientation.signs box27654_12_gram19_run0 0 0 1 7 (-106478359792126) false = box27654_12_gram19_left := by decide +kernel

private def box27654_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_12_gram19_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
private def box27654_12_gram19_right : Option (Grid 12) := box27654_12_gram19_rightRows.map Grid.ofRows
private theorem box27654_12_gram19_right_eq : splitChild? row27654Orientation.signs box27654_12_gram19_run0 0 0 1 7 (-106478359792126) true = box27654_12_gram19_right := by decide +kernel

private def box27654_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram19_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_12_gram20_run0 : Option (Grid 12) := box27654_12_gram20_run0Rows.map Grid.ofRows
private theorem box27654_12_gram20_run0_eq : (box27654_12_gram19_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_12_gram20_run0 := by decide +kernel

private theorem box27654_12_gram20_run : box27654_12_gram19_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_12_gram20_run0 :=
  box27654_12_gram20_run0_eq

def box27654_12_gram20 : Tree 12 := .close 1 0x7210
private theorem box27654_12_gram20_checked : box27654_12_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_12_gram20_run (by decide +kernel)

private def box27654_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram19_right.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a45073504350a150b0a950a9a095a0b4b0848493b98390538072b0718741849098409540b375b17584939053985285328471a45153414031b54095408432547143715071))).map Grid.toRows)
private def box27654_12_gram21_run0 : Option (Grid 12) := box27654_12_gram21_run0Rows.map Grid.ofRows
private theorem box27654_12_gram21_run0_eq : (box27654_12_gram19_right.bind (run row27654Orientation.signs 32 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a45073504350a150b0a950a9a095a0b4b0848493b98390538072b0718741849098409540b375b17584939053985285328471a45153414031b54095408432547143715071)) = box27654_12_gram21_run0 := by decide +kernel

private def box27654_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram21_run0.bind (run row27654Orientation.signs 15 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a4507350))).map Grid.toRows)
private def box27654_12_gram21_run32 : Option (Grid 12) := box27654_12_gram21_run32Rows.map Grid.ofRows
private theorem box27654_12_gram21_run32_eq : (box27654_12_gram21_run0.bind (run row27654Orientation.signs 15 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a4507350)) = box27654_12_gram21_run32 := by decide +kernel

private theorem box27654_12_gram21_run : box27654_12_gram19_right.bind (run row27654Orientation.signs 47 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a45073504350a150b0a950a9a095a0b4b0848493b98390538072b0718741849098409540b375b17584939053985285328471a45153414031b54095408432547143715071) = box27654_12_gram21_run32 :=
  run_from_eq row27654Orientation.signs 32 15 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a45073504350a150b0a950a9a095a0b4b0848493b98390538072b0718741849098409540b375b17584939053985285328471a45153414031b54095408432547143715071 box27654_12_gram21_run0_eq (box27654_12_gram21_run32_eq)

def box27654_12_gram21 : Tree 12 := .close 47 0xb0a4a094b0848493905380724371a4518741403184b095a0a490a45073504350a150b0a950a9a095a0b4b0848493b98390538072b0718741849098409540b375b17584939053985285328471a45153414031b54095408432547143715071
private theorem box27654_12_gram21_checked : box27654_12_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram21_run (by decide +kernel)

def box27654_12_gram19 : Tree 12 := .split 9 0xb07242b7b287925380728721327021707310 1 7 (-106478359792126) box27654_12_gram20 box27654_12_gram21
private theorem box27654_12_gram19_checked : box27654_12_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram19_run box27654_12_gram19_left_eq box27654_12_gram19_right_eq box27654_12_gram20_checked box27654_12_gram21_checked

private def box27654_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_12_gram18_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_12_gram22_run0 : Option (Grid 12) := box27654_12_gram22_run0Rows.map Grid.ofRows
private theorem box27654_12_gram22_run0_eq : (box27654_12_gram18_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_12_gram22_run0 := by decide +kernel

private theorem box27654_12_gram22_run : box27654_12_gram18_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_12_gram22_run0 :=
  box27654_12_gram22_run0_eq

def box27654_12_gram22 : Tree 12 := .close 1 0x7210
private theorem box27654_12_gram22_checked : box27654_12_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27654_12_gram22_run (by decide +kernel)

def box27654_12_gram18 : Tree 12 := .split 4 0x7341435095405071 0 7 (108250116031866) box27654_12_gram19 box27654_12_gram22
private theorem box27654_12_gram18_checked : box27654_12_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram18_run box27654_12_gram18_left_eq box27654_12_gram18_right_eq box27654_12_gram19_checked box27654_12_gram22_checked

def box27654_12_gram16 : Tree 12 := .split 0 0x0 1 7 (-115355048492978) box27654_12_gram17 box27654_12_gram18
private theorem box27654_12_gram16_checked : box27654_12_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram16_run box27654_12_gram16_left_eq box27654_12_gram16_right_eq box27654_12_gram17_checked box27654_12_gram18_checked

def box27654_12_gram6 : Tree 12 := .split 2 0x95415471 0 7 (97961261406468) box27654_12_gram7 box27654_12_gram16
private theorem box27654_12_gram6_checked : box27654_12_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram6_run box27654_12_gram6_left_eq box27654_12_gram6_right_eq box27654_12_gram7_checked box27654_12_gram16_checked

def box27654_12_gram4 : Tree 12 := .split 0 0x0 1 7 (-133108425894682) box27654_12_gram5 box27654_12_gram6
private theorem box27654_12_gram4_checked : box27654_12_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_12_gram4_run box27654_12_gram4_left_eq box27654_12_gram4_right_eq box27654_12_gram5_checked box27654_12_gram6_checked

def box27654_12_gram2 : Tree 12 := .split 0 0x0 0 7 (77383552155673) box27654_12_gram3 box27654_12_gram4
theorem box27654_12_gram2_checked : box27654_12_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_12_gram2_run box27654_12_gram2_left_eq box27654_12_gram2_right_eq box27654_12_gram3_checked box27654_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
