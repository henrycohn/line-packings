module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram2_left.bind (run row27658Orientation.signs 9 0x321076535021213032102130327097407130))).map Grid.toRows)
private def box27658_0_gram3_run0 : Option (Grid 12) := box27658_0_gram3_run0Rows.map Grid.ofRows
private theorem box27658_0_gram3_run0_eq : (box27658_0_gram2_left.bind (run row27658Orientation.signs 9 0x321076535021213032102130327097407130)) = box27658_0_gram3_run0 := by decide +kernel

private theorem box27658_0_gram3_run : box27658_0_gram2_left.bind (run row27658Orientation.signs 9 0x321076535021213032102130327097407130) = box27658_0_gram3_run0 :=
  box27658_0_gram3_run0_eq

private def box27658_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram3_run0 0 0 1 7 (-142287938624629) false).map Grid.toRows)
private def box27658_0_gram3_left : Option (Grid 12) := box27658_0_gram3_leftRows.map Grid.ofRows
private theorem box27658_0_gram3_left_eq : splitChild? row27658Orientation.signs box27658_0_gram3_run0 0 0 1 7 (-142287938624629) false = box27658_0_gram3_left := by decide +kernel

private def box27658_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram3_run0 0 0 1 7 (-142287938624629) true).map Grid.toRows)
private def box27658_0_gram3_right : Option (Grid 12) := box27658_0_gram3_rightRows.map Grid.ofRows
private theorem box27658_0_gram3_right_eq : splitChild? row27658Orientation.signs box27658_0_gram3_run0 0 0 1 7 (-142287938624629) true = box27658_0_gram3_right := by decide +kernel

private def box27658_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram3_left.bind (run row27658Orientation.signs 32 0x613240512130321043759073732153215021974021303210527390737321532121303210b184b193b08321303210b3844350213095749174917380736172763280325471827132717321))).map Grid.toRows)
private def box27658_0_gram4_run0 : Option (Grid 12) := box27658_0_gram4_run0Rows.map Grid.ofRows
private theorem box27658_0_gram4_run0_eq : (box27658_0_gram3_left.bind (run row27658Orientation.signs 32 0x613240512130321043759073732153215021974021303210527390737321532121303210b184b193b08321303210b3844350213095749174917380736172763280325471827132717321)) = box27658_0_gram4_run0 := by decide +kernel

private def box27658_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram4_run0.bind (run row27658Orientation.signs 5 0x61324051213032104375))).map Grid.toRows)
private def box27658_0_gram4_run32 : Option (Grid 12) := box27658_0_gram4_run32Rows.map Grid.ofRows
private theorem box27658_0_gram4_run32_eq : (box27658_0_gram4_run0.bind (run row27658Orientation.signs 5 0x61324051213032104375)) = box27658_0_gram4_run32 := by decide +kernel

private theorem box27658_0_gram4_run : box27658_0_gram3_left.bind (run row27658Orientation.signs 37 0x613240512130321043759073732153215021974021303210527390737321532121303210b184b193b08321303210b3844350213095749174917380736172763280325471827132717321) = box27658_0_gram4_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x613240512130321043759073732153215021974021303210527390737321532121303210b184b193b08321303210b3844350213095749174917380736172763280325471827132717321 box27658_0_gram4_run0_eq (box27658_0_gram4_run32_eq)

private def box27658_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram4_run32 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27658_0_gram4_left : Option (Grid 12) := box27658_0_gram4_leftRows.map Grid.ofRows
private theorem box27658_0_gram4_left_eq : splitChild? row27658Orientation.signs box27658_0_gram4_run32 0 0 0 7 (37428308195352) false = box27658_0_gram4_left := by decide +kernel

private def box27658_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram4_run32 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27658_0_gram4_right : Option (Grid 12) := box27658_0_gram4_rightRows.map Grid.ofRows
private theorem box27658_0_gram4_right_eq : splitChild? row27658Orientation.signs box27658_0_gram4_run32 0 0 0 7 (37428308195352) true = box27658_0_gram4_right := by decide +kernel

private def box27658_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram4_left.bind (run row27658Orientation.signs 32 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261a351862153215021b290957092709740b5402130612063976097a175b08495735273617390738073763265324051403154705370437032707350974071307320))).map Grid.toRows)
private def box27658_0_gram5_run0 : Option (Grid 12) := box27658_0_gram5_run0Rows.map Grid.ofRows
private theorem box27658_0_gram5_run0_eq : (box27658_0_gram4_left.bind (run row27658Orientation.signs 32 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261a351862153215021b290957092709740b5402130612063976097a175b08495735273617390738073763265324051403154705370437032707350974071307320)) = box27658_0_gram5_run0 := by decide +kernel

private def box27658_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram5_run0.bind (run row27658Orientation.signs 23 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261))).map Grid.toRows)
private def box27658_0_gram5_run32 : Option (Grid 12) := box27658_0_gram5_run32Rows.map Grid.ofRows
private theorem box27658_0_gram5_run32_eq : (box27658_0_gram5_run0.bind (run row27658Orientation.signs 23 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261)) = box27658_0_gram5_run32 := by decide +kernel

private theorem box27658_0_gram5_run : box27658_0_gram4_left.bind (run row27658Orientation.signs 55 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261a351862153215021b290957092709740b5402130612063976097a175b08495735273617390738073763265324051403154705370437032707350974071307320) = box27658_0_gram5_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261a351862153215021b290957092709740b5402130612063976097a175b08495735273617390738073763265324051403154705370437032707350974071307320 box27658_0_gram5_run0_eq (box27658_0_gram5_run32_eq)

def box27658_0_gram5 : Tree 12 := .close 55 0x625121306120321065ba6097b5a652a6b6a5a295b593b683657352739073a9637053b352a35286327632b281a261a351862153215021b290957092709740b5402130612063976097a175b08495735273617390738073763265324051403154705370437032707350974071307320
private theorem box27658_0_gram5_checked : box27658_0_gram5.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram5_run (by decide +kernel)

private def box27658_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram4_right.bind (run row27658Orientation.signs 32 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b6215321b7909740b5404310b084527390735073b152b281405140315321b290927043509740b540b084527361739073807350735471437180714031437071307310))).map Grid.toRows)
private def box27658_0_gram6_run0 : Option (Grid 12) := box27658_0_gram6_run0Rows.map Grid.ofRows
private theorem box27658_0_gram6_run0_eq : (box27658_0_gram4_right.bind (run row27658Orientation.signs 32 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b6215321b7909740b5404310b084527390735073b152b281405140315321b290927043509740b540b084527361739073807350735471437180714031437071307310)) = box27658_0_gram6_run0 := by decide +kernel

private def box27658_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram6_run0.bind (run row27658Orientation.signs 26 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b621))).map Grid.toRows)
private def box27658_0_gram6_run32 : Option (Grid 12) := box27658_0_gram6_run32Rows.map Grid.ofRows
private theorem box27658_0_gram6_run32_eq : (box27658_0_gram6_run0.bind (run row27658Orientation.signs 26 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b621)) = box27658_0_gram6_run32 := by decide +kernel

private theorem box27658_0_gram6_run : box27658_0_gram4_right.bind (run row27658Orientation.signs 58 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b6215321b7909740b5404310b084527390735073b152b281405140315321b290927043509740b540b084527361739073807350735471437180714031437071307310) = box27658_0_gram6_run32 :=
  run_from_eq row27658Orientation.signs 32 26 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b6215321b7909740b5404310b084527390735073b152b281405140315321b290927043509740b540b084527361739073807350735471437180714031437071307310 box27658_0_gram6_run0_eq (box27658_0_gram6_run32_eq)

def box27658_0_gram6 : Tree 12 := .close 58 0x7165657361527632613265ba6397b6a5657376537632b62153219740b54065ba6397b175b0845273907350737632b2814031b6215321b7909740b5404310b084527390735073b152b281405140315321b290927043509740b540b084527361739073807350735471437180714031437071307310
private theorem box27658_0_gram6_checked : box27658_0_gram6.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram6_run (by decide +kernel)

def box27658_0_gram4 : Tree 12 := .split 37 0x613240512130321043759073732153215021974021303210527390737321532121303210b184b193b08321303210b3844350213095749174917380736172763280325471827132717321 0 7 (37428308195352) box27658_0_gram5 box27658_0_gram6
private theorem box27658_0_gram4_checked : box27658_0_gram4.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram4_run box27658_0_gram4_left_eq box27658_0_gram4_right_eq box27658_0_gram5_checked box27658_0_gram6_checked

private def box27658_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram3_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_0_gram7_run0 : Option (Grid 12) := box27658_0_gram7_run0Rows.map Grid.ofRows
private theorem box27658_0_gram7_run0_eq : (box27658_0_gram3_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_0_gram7_run0 := by decide +kernel

private theorem box27658_0_gram7_run : box27658_0_gram3_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_0_gram7_run0 :=
  box27658_0_gram7_run0_eq

private def box27658_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram7_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27658_0_gram7_left : Option (Grid 12) := box27658_0_gram7_leftRows.map Grid.ofRows
private theorem box27658_0_gram7_left_eq : splitChild? row27658Orientation.signs box27658_0_gram7_run0 0 0 0 7 (37428308195352) false = box27658_0_gram7_left := by decide +kernel

private def box27658_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram7_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27658_0_gram7_right : Option (Grid 12) := box27658_0_gram7_rightRows.map Grid.ofRows
private theorem box27658_0_gram7_right_eq : splitChild? row27658Orientation.signs box27658_0_gram7_run0 0 0 0 7 (37428308195352) true = box27658_0_gram7_right := by decide +kernel

private def box27658_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram7_left.bind (run row27658Orientation.signs 8 0x51705071504140315470437071307320))).map Grid.toRows)
private def box27658_0_gram8_run0 : Option (Grid 12) := box27658_0_gram8_run0Rows.map Grid.ofRows
private theorem box27658_0_gram8_run0_eq : (box27658_0_gram7_left.bind (run row27658Orientation.signs 8 0x51705071504140315470437071307320)) = box27658_0_gram8_run0 := by decide +kernel

private theorem box27658_0_gram8_run : box27658_0_gram7_left.bind (run row27658Orientation.signs 8 0x51705071504140315470437071307320) = box27658_0_gram8_run0 :=
  box27658_0_gram8_run0_eq

def box27658_0_gram8 : Tree 12 := .close 8 0x51705071504140315470437071307320
private theorem box27658_0_gram8_checked : box27658_0_gram8.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram8_run (by decide +kernel)

private def box27658_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram7_right.bind (run row27658Orientation.signs 18 0x502173203210b38450738672763253214350213073203210213091747692927032709740))).map Grid.toRows)
private def box27658_0_gram9_run0 : Option (Grid 12) := box27658_0_gram9_run0Rows.map Grid.ofRows
private theorem box27658_0_gram9_run0_eq : (box27658_0_gram7_right.bind (run row27658Orientation.signs 18 0x502173203210b38450738672763253214350213073203210213091747692927032709740)) = box27658_0_gram9_run0 := by decide +kernel

private theorem box27658_0_gram9_run : box27658_0_gram7_right.bind (run row27658Orientation.signs 18 0x502173203210b38450738672763253214350213073203210213091747692927032709740) = box27658_0_gram9_run0 :=
  box27658_0_gram9_run0_eq

private def box27658_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram9_run0 0 0 1 7 (-123285595551537) false).map Grid.toRows)
private def box27658_0_gram9_left : Option (Grid 12) := box27658_0_gram9_leftRows.map Grid.ofRows
private theorem box27658_0_gram9_left_eq : splitChild? row27658Orientation.signs box27658_0_gram9_run0 0 0 1 7 (-123285595551537) false = box27658_0_gram9_left := by decide +kernel

private def box27658_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram9_run0 0 0 1 7 (-123285595551537) true).map Grid.toRows)
private def box27658_0_gram9_right : Option (Grid 12) := box27658_0_gram9_rightRows.map Grid.ofRows
private theorem box27658_0_gram9_right_eq : splitChild? row27658Orientation.signs box27658_0_gram9_run0 0 0 1 7 (-123285595551537) true = box27658_0_gram9_right := by decide +kernel

private def box27658_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram9_left.bind (run row27658Orientation.signs 10 0xb384425185414350917450735471437182717310))).map Grid.toRows)
private def box27658_0_gram10_run0 : Option (Grid 12) := box27658_0_gram10_run0Rows.map Grid.ofRows
private theorem box27658_0_gram10_run0_eq : (box27658_0_gram9_left.bind (run row27658Orientation.signs 10 0xb384425185414350917450735471437182717310)) = box27658_0_gram10_run0 := by decide +kernel

private theorem box27658_0_gram10_run : box27658_0_gram9_left.bind (run row27658Orientation.signs 10 0xb384425185414350917450735471437182717310) = box27658_0_gram10_run0 :=
  box27658_0_gram10_run0_eq

private def box27658_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram10_run0 0 0 0 7 (49337523256073) false).map Grid.toRows)
private def box27658_0_gram10_left : Option (Grid 12) := box27658_0_gram10_leftRows.map Grid.ofRows
private theorem box27658_0_gram10_left_eq : splitChild? row27658Orientation.signs box27658_0_gram10_run0 0 0 0 7 (49337523256073) false = box27658_0_gram10_left := by decide +kernel

private def box27658_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram10_run0 0 0 0 7 (49337523256073) true).map Grid.toRows)
private def box27658_0_gram10_right : Option (Grid 12) := box27658_0_gram10_rightRows.map Grid.ofRows
private theorem box27658_0_gram10_right_eq : splitChild? row27658Orientation.signs box27658_0_gram10_run0 0 0 0 7 (49337523256073) true = box27658_0_gram10_right := by decide +kernel

private def box27658_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram10_left.bind (run row27658Orientation.signs 32 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b19390738073915276325021957092705270917073509740b5409540213032106397b0a5b584b08490738073a052405185215021527073509740b54021305210b084b08390738073763250714071327097407320))).map Grid.toRows)
private def box27658_0_gram11_run0 : Option (Grid 12) := box27658_0_gram11_run0Rows.map Grid.ofRows
private theorem box27658_0_gram11_run0_eq : (box27658_0_gram10_left.bind (run row27658Orientation.signs 32 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b19390738073915276325021957092705270917073509740b5409540213032106397b0a5b584b08490738073a052405185215021527073509740b54021305210b084b08390738073763250714071327097407320)) = box27658_0_gram11_run0 := by decide +kernel

private def box27658_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram11_run0.bind (run row27658Orientation.signs 32 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b193907380739152763250219570927052709170))).map Grid.toRows)
private def box27658_0_gram11_run32 : Option (Grid 12) := box27658_0_gram11_run32Rows.map Grid.ofRows
private theorem box27658_0_gram11_run32_eq : (box27658_0_gram11_run0.bind (run row27658Orientation.signs 32 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b193907380739152763250219570927052709170)) = box27658_0_gram11_run32 := by decide +kernel

private def box27658_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram11_run32.bind (run row27658Orientation.signs 31 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397))).map Grid.toRows)
private def box27658_0_gram11_run64 : Option (Grid 12) := box27658_0_gram11_run64Rows.map Grid.ofRows
private theorem box27658_0_gram11_run64_eq : (box27658_0_gram11_run32.bind (run row27658Orientation.signs 31 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397)) = box27658_0_gram11_run64 := by decide +kernel

private theorem box27658_0_gram11_run : box27658_0_gram10_left.bind (run row27658Orientation.signs 95 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b19390738073915276325021957092705270917073509740b5409540213032106397b0a5b584b08490738073a052405185215021527073509740b54021305210b084b08390738073763250714071327097407320) = box27658_0_gram11_run64 :=
  run_from_eq row27658Orientation.signs 32 63 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b19390738073915276325021957092705270917073509740b5409540213032106397b0a5b584b08490738073a052405185215021527073509740b54021305210b084b08390738073763250714071327097407320 box27658_0_gram11_run0_eq (run_from_eq row27658Orientation.signs 32 31 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b193907380739152763250219570927052709170 box27658_0_gram11_run32_eq (box27658_0_gram11_run64_eq))

def box27658_0_gram11 : Tree 12 := .close 95 0x716565939562635253219570927097402130321065ba6397b593b68395739073b3527632b281b2614051862153215021b690957052707350213032106397b296b6a5b175657390737632613253215021b790b2909740b54021306120321065ba63976097b0a5b184b084b19390738073915276325021957092705270917073509740b5409540213032106397b0a5b584b08490738073a052405185215021527073509740b54021305210b084b08390738073763250714071327097407320
private theorem box27658_0_gram11_checked : box27658_0_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram11_run (by decide +kernel)

private def box27658_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram10_right.bind (run row27658Orientation.signs 14 0x50212130321050734051213061206097b08380738071327097407310))).map Grid.toRows)
private def box27658_0_gram12_run0 : Option (Grid 12) := box27658_0_gram12_run0Rows.map Grid.ofRows
private theorem box27658_0_gram12_run0_eq : (box27658_0_gram10_right.bind (run row27658Orientation.signs 14 0x50212130321050734051213061206097b08380738071327097407310)) = box27658_0_gram12_run0 := by decide +kernel

private theorem box27658_0_gram12_run : box27658_0_gram10_right.bind (run row27658Orientation.signs 14 0x50212130321050734051213061206097b08380738071327097407310) = box27658_0_gram12_run0 :=
  box27658_0_gram12_run0_eq

private def box27658_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram12_run0 0 0 1 7 (-132786767088083) false).map Grid.toRows)
private def box27658_0_gram12_left : Option (Grid 12) := box27658_0_gram12_leftRows.map Grid.ofRows
private theorem box27658_0_gram12_left_eq : splitChild? row27658Orientation.signs box27658_0_gram12_run0 0 0 1 7 (-132786767088083) false = box27658_0_gram12_left := by decide +kernel

private def box27658_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram12_run0 0 0 1 7 (-132786767088083) true).map Grid.toRows)
private def box27658_0_gram12_right : Option (Grid 12) := box27658_0_gram12_rightRows.map Grid.ofRows
private theorem box27658_0_gram12_right_eq : splitChild? row27658Orientation.signs box27658_0_gram12_run0 0 0 1 7 (-132786767088083) true = box27658_0_gram12_right := by decide +kernel

private def box27658_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram12_left.bind (run row27658Orientation.signs 32 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b54065ba6397b175b184b084b1939073405140315021b790437092709740b5402130b384b08491746173907380737632547143718271807150714031437032707310))).map Grid.toRows)
private def box27658_0_gram13_run0 : Option (Grid 12) := box27658_0_gram13_run0Rows.map Grid.ofRows
private theorem box27658_0_gram13_run0_eq : (box27658_0_gram12_left.bind (run row27658Orientation.signs 32 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b54065ba6397b175b184b084b1939073405140315021b790437092709740b5402130b384b08491746173907380737632547143718271807150714031437032707310)) = box27658_0_gram13_run0 := by decide +kernel

private def box27658_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram13_run0.bind (run row27658Orientation.signs 32 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b540))).map Grid.toRows)
private def box27658_0_gram13_run32 : Option (Grid 12) := box27658_0_gram13_run32Rows.map Grid.ofRows
private theorem box27658_0_gram13_run32_eq : (box27658_0_gram13_run0.bind (run row27658Orientation.signs 32 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b540)) = box27658_0_gram13_run32 := by decide +kernel

private def box27658_0_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram13_run32.bind (run row27658Orientation.signs 22 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273))).map Grid.toRows)
private def box27658_0_gram13_run64 : Option (Grid 12) := box27658_0_gram13_run64Rows.map Grid.ofRows
private theorem box27658_0_gram13_run64_eq : (box27658_0_gram13_run32.bind (run row27658Orientation.signs 22 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273)) = box27658_0_gram13_run64 := by decide +kernel

private theorem box27658_0_gram13_run : box27658_0_gram12_left.bind (run row27658Orientation.signs 86 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b54065ba6397b175b184b084b1939073405140315021b790437092709740b5402130b384b08491746173907380737632547143718271807150714031437032707310) = box27658_0_gram13_run64 :=
  run_from_eq row27658Orientation.signs 32 54 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b54065ba6397b175b184b084b1939073405140315021b790437092709740b5402130b384b08491746173907380737632547143718271807150714031437032707310 box27658_0_gram13_run0_eq (run_from_eq row27658Orientation.signs 32 22 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b540 box27658_0_gram13_run32_eq (box27658_0_gram13_run64_eq))

def box27658_0_gram13 : Tree 12 := .close 86 0xb38686b5b6a5b3956395b593859365739562b3527632b62186219270954065ba86b96397b296b6a565735273907376326132b28153414031b6214370927098409740b54065ba6397b296b6a5b175b08465739073507376326132b28153414031b790b290987043709740b54065ba6397b175b184b084b1939073405140315021b790437092709740b5402130b384b08491746173907380737632547143718271807150714031437032707310
private theorem box27658_0_gram13_checked : box27658_0_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram13_run (by decide +kernel)

private def box27658_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram12_right.bind (run row27658Orientation.signs 32 0x21baa296a952a152b281b296a296b175b2909270a950b7409740b5409540b0a5b184b084b193907340519740b540b384b08480734352a05254715271427150714071532150213270917021707310))).map Grid.toRows)
private def box27658_0_gram14_run0 : Option (Grid 12) := box27658_0_gram14_run0Rows.map Grid.ofRows
private theorem box27658_0_gram14_run0_eq : (box27658_0_gram12_right.bind (run row27658Orientation.signs 32 0x21baa296a952a152b281b296a296b175b2909270a950b7409740b5409540b0a5b184b084b193907340519740b540b384b08480734352a05254715271427150714071532150213270917021707310)) = box27658_0_gram14_run0 := by decide +kernel

private def box27658_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram14_run0.bind (run row27658Orientation.signs 7 0x21baa296a952a152b281b296a296))).map Grid.toRows)
private def box27658_0_gram14_run32 : Option (Grid 12) := box27658_0_gram14_run32Rows.map Grid.ofRows
private theorem box27658_0_gram14_run32_eq : (box27658_0_gram14_run0.bind (run row27658Orientation.signs 7 0x21baa296a952a152b281b296a296)) = box27658_0_gram14_run32 := by decide +kernel

private theorem box27658_0_gram14_run : box27658_0_gram12_right.bind (run row27658Orientation.signs 39 0x21baa296a952a152b281b296a296b175b2909270a950b7409740b5409540b0a5b184b084b193907340519740b540b384b08480734352a05254715271427150714071532150213270917021707310) = box27658_0_gram14_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21baa296a952a152b281b296a296b175b2909270a950b7409740b5409540b0a5b184b084b193907340519740b540b384b08480734352a05254715271427150714071532150213270917021707310 box27658_0_gram14_run0_eq (box27658_0_gram14_run32_eq)

def box27658_0_gram14 : Tree 12 := .close 39 0x21baa296a952a152b281b296a296b175b2909270a950b7409740b5409540b0a5b184b084b193907340519740b540b384b08480734352a05254715271427150714071532150213270917021707310
private theorem box27658_0_gram14_checked : box27658_0_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram14_run (by decide +kernel)

def box27658_0_gram12 : Tree 12 := .split 14 0x50212130321050734051213061206097b08380738071327097407310 1 7 (-132786767088083) box27658_0_gram13 box27658_0_gram14
private theorem box27658_0_gram12_checked : box27658_0_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram12_run box27658_0_gram12_left_eq box27658_0_gram12_right_eq box27658_0_gram13_checked box27658_0_gram14_checked

def box27658_0_gram10 : Tree 12 := .split 10 0xb384425185414350917450735471437182717310 0 7 (49337523256073) box27658_0_gram11 box27658_0_gram12
private theorem box27658_0_gram10_checked : box27658_0_gram10.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram10_run box27658_0_gram10_left_eq box27658_0_gram10_right_eq box27658_0_gram11_checked box27658_0_gram12_checked

private def box27658_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram9_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b290987084705470327091709740b540213073207310531032106097b0a5b0848073a052763270514051502173509740b540213053105210b094b084b083807354715071407132707310))).map Grid.toRows)
private def box27658_0_gram15_run0 : Option (Grid 12) := box27658_0_gram15_run0Rows.map Grid.ofRows
private theorem box27658_0_gram15_run0_eq : (box27658_0_gram9_right.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b290987084705470327091709740b540213073207310531032106097b0a5b0848073a052763270514051502173509740b540213053105210b094b084b083807354715071407132707310)) = box27658_0_gram15_run0 := by decide +kernel

private def box27658_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram15_run0.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b2909870847054703270))).map Grid.toRows)
private def box27658_0_gram15_run32 : Option (Grid 12) := box27658_0_gram15_run32Rows.map Grid.ofRows
private theorem box27658_0_gram15_run32_eq : (box27658_0_gram15_run0.bind (run row27658Orientation.signs 32 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b2909870847054703270)) = box27658_0_gram15_run32 := by decide +kernel

private def box27658_0_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram15_run32.bind (run row27658Orientation.signs 2 0x21b6b176))).map Grid.toRows)
private def box27658_0_gram15_run64 : Option (Grid 12) := box27658_0_gram15_run64Rows.map Grid.ofRows
private theorem box27658_0_gram15_run64_eq : (box27658_0_gram15_run32.bind (run row27658Orientation.signs 2 0x21b6b176)) = box27658_0_gram15_run64 := by decide +kernel

private theorem box27658_0_gram15_run : box27658_0_gram9_right.bind (run row27658Orientation.signs 66 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b290987084705470327091709740b540213073207310531032106097b0a5b0848073a052763270514051502173509740b540213053105210b094b084b083807354715071407132707310) = box27658_0_gram15_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b290987084705470327091709740b540213073207310531032106097b0a5b0848073a052763270514051502173509740b540213053105210b094b084b083807354715071407132707310 box27658_0_gram15_run0_eq (run_from_eq row27658Orientation.signs 32 2 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b2909870847054703270 box27658_0_gram15_run32_eq (box27658_0_gram15_run64_eq))

def box27658_0_gram15 : Tree 12 := .close 66 0x21b6b176b6a5b175b1846152763265326132b2818271b170b6506150b740b5402130321065ba63976097b0a5b08481939073807376326532b690b290987084705470327091709740b540213073207310531032106097b0a5b0848073a052763270514051502173509740b540213053105210b094b084b083807354715071407132707310
private theorem box27658_0_gram15_checked : box27658_0_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram15_run (by decide +kernel)

def box27658_0_gram9 : Tree 12 := .split 18 0x502173203210b38450738672763253214350213073203210213091747692927032709740 1 7 (-123285595551537) box27658_0_gram10 box27658_0_gram15
private theorem box27658_0_gram9_checked : box27658_0_gram9.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram9_run box27658_0_gram9_left_eq box27658_0_gram9_right_eq box27658_0_gram10_checked box27658_0_gram15_checked

def box27658_0_gram7 : Tree 12 := .split 1 0x5471 0 7 (37428308195352) box27658_0_gram8 box27658_0_gram9
private theorem box27658_0_gram7_checked : box27658_0_gram7.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram7_run box27658_0_gram7_left_eq box27658_0_gram7_right_eq box27658_0_gram8_checked box27658_0_gram9_checked

def box27658_0_gram3 : Tree 12 := .split 9 0x321076535021213032102130327097407130 1 7 (-142287938624629) box27658_0_gram4 box27658_0_gram7
theorem box27658_0_gram3_checked : box27658_0_gram3.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram3_run box27658_0_gram3_left_eq box27658_0_gram3_right_eq box27658_0_gram4_checked box27658_0_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
