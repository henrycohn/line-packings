module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram469_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_4_gram487_run0 : Option (Grid 12) := box27686_4_gram487_run0Rows.map Grid.ofRows
private theorem box27686_4_gram487_run0_eq : (box27686_4_gram469_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_4_gram487_run0 := by decide +kernel

private theorem box27686_4_gram487_run : box27686_4_gram469_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_4_gram487_run0 :=
  box27686_4_gram487_run0_eq

private def box27686_4_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram487_run0 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram487_left : Option (Grid 12) := box27686_4_gram487_leftRows.map Grid.ofRows
private theorem box27686_4_gram487_left_eq : splitChild? row27686Orientation.signs box27686_4_gram487_run0 0 0 1 7 (-39373272796631) false = box27686_4_gram487_left := by decide +kernel

private def box27686_4_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram487_run0 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram487_right : Option (Grid 12) := box27686_4_gram487_rightRows.map Grid.ofRows
private theorem box27686_4_gram487_right_eq : splitChild? row27686Orientation.signs box27686_4_gram487_run0 0 0 1 7 (-39373272796631) true = box27686_4_gram487_right := by decide +kernel

private def box27686_4_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram487_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031))).map Grid.toRows)
private def box27686_4_gram488_run0 : Option (Grid 12) := box27686_4_gram488_run0Rows.map Grid.ofRows
private theorem box27686_4_gram488_run0_eq : (box27686_4_gram487_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031)) = box27686_4_gram488_run0 := by decide +kernel

private theorem box27686_4_gram488_run : box27686_4_gram487_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031) = box27686_4_gram488_run0 :=
  box27686_4_gram488_run0_eq

def box27686_4_gram488 : Tree 12 := .close 8 0x817481738490984084a78073a4717031
private theorem box27686_4_gram488_checked : box27686_4_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram487_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram488_run (by decide +kernel)

private def box27686_4_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram487_right.bind (run row27686Orientation.signs 2 0x70818073))).map Grid.toRows)
private def box27686_4_gram489_run0 : Option (Grid 12) := box27686_4_gram489_run0Rows.map Grid.ofRows
private theorem box27686_4_gram489_run0_eq : (box27686_4_gram487_right.bind (run row27686Orientation.signs 2 0x70818073)) = box27686_4_gram489_run0 := by decide +kernel

private theorem box27686_4_gram489_run : box27686_4_gram487_right.bind (run row27686Orientation.signs 2 0x70818073) = box27686_4_gram489_run0 :=
  box27686_4_gram489_run0_eq

private def box27686_4_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram489_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram489_left : Option (Grid 12) := box27686_4_gram489_leftRows.map Grid.ofRows
private theorem box27686_4_gram489_left_eq : splitChild? row27686Orientation.signs box27686_4_gram489_run0 0 0 1 10 (39373272796630) false = box27686_4_gram489_left := by decide +kernel

private def box27686_4_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram489_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram489_right : Option (Grid 12) := box27686_4_gram489_rightRows.map Grid.ofRows
private theorem box27686_4_gram489_right_eq : splitChild? row27686Orientation.signs box27686_4_gram489_run0 0 0 1 10 (39373272796630) true = box27686_4_gram489_right := by decide +kernel

private def box27686_4_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram489_left.bind (run row27686Orientation.signs 18 0x76536372708140818490327084a780737653637287a1708198308173807387a175a1a471))).map Grid.toRows)
private def box27686_4_gram490_run0 : Option (Grid 12) := box27686_4_gram490_run0Rows.map Grid.ofRows
private theorem box27686_4_gram490_run0_eq : (box27686_4_gram489_left.bind (run row27686Orientation.signs 18 0x76536372708140818490327084a780737653637287a1708198308173807387a175a1a471)) = box27686_4_gram490_run0 := by decide +kernel

private theorem box27686_4_gram490_run : box27686_4_gram489_left.bind (run row27686Orientation.signs 18 0x76536372708140818490327084a780737653637287a1708198308173807387a175a1a471) = box27686_4_gram490_run0 :=
  box27686_4_gram490_run0_eq

private def box27686_4_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram490_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram490_left : Option (Grid 12) := box27686_4_gram490_leftRows.map Grid.ofRows
private theorem box27686_4_gram490_left_eq : splitChild? row27686Orientation.signs box27686_4_gram490_run0 0 0 3 7 (95779963080124) false = box27686_4_gram490_left := by decide +kernel

private def box27686_4_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram490_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram490_right : Option (Grid 12) := box27686_4_gram490_rightRows.map Grid.ofRows
private theorem box27686_4_gram490_right_eq : splitChild? row27686Orientation.signs box27686_4_gram490_run0 0 0 3 7 (95779963080124) true = box27686_4_gram490_right := by decide +kernel

private def box27686_4_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram490_left.bind (run row27686Orientation.signs 6 0x637276536372849032708073))).map Grid.toRows)
private def box27686_4_gram491_run0 : Option (Grid 12) := box27686_4_gram491_run0Rows.map Grid.ofRows
private theorem box27686_4_gram491_run0_eq : (box27686_4_gram490_left.bind (run row27686Orientation.signs 6 0x637276536372849032708073)) = box27686_4_gram491_run0 := by decide +kernel

private theorem box27686_4_gram491_run : box27686_4_gram490_left.bind (run row27686Orientation.signs 6 0x637276536372849032708073) = box27686_4_gram491_run0 :=
  box27686_4_gram491_run0_eq

private def box27686_4_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram491_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram491_left : Option (Grid 12) := box27686_4_gram491_leftRows.map Grid.ofRows
private theorem box27686_4_gram491_left_eq : splitChild? row27686Orientation.signs box27686_4_gram491_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram491_left := by decide +kernel

private def box27686_4_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram491_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram491_right : Option (Grid 12) := box27686_4_gram491_rightRows.map Grid.ofRows
private theorem box27686_4_gram491_right_eq : splitChild? row27686Orientation.signs box27686_4_gram491_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram491_right := by decide +kernel

private def box27686_4_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram491_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471))).map Grid.toRows)
private def box27686_4_gram492_run0 : Option (Grid 12) := box27686_4_gram492_run0Rows.map Grid.ofRows
private theorem box27686_4_gram492_run0_eq : (box27686_4_gram491_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471)) = box27686_4_gram492_run0 := by decide +kernel

private theorem box27686_4_gram492_run : box27686_4_gram491_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471) = box27686_4_gram492_run0 :=
  box27686_4_gram492_run0_eq

def box27686_4_gram492 : Tree 12 := .close 4 0x8174817384a1a471
private theorem box27686_4_gram492_checked : box27686_4_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram492_run (by decide +kernel)

private def box27686_4_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram491_right.bind (run row27686Orientation.signs 32 0x82b6b253b3528640b398b586528664a585738273a65363726072408185419840864064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37175417031))).map Grid.toRows)
private def box27686_4_gram493_run0 : Option (Grid 12) := box27686_4_gram493_run0Rows.map Grid.ofRows
private theorem box27686_4_gram493_run0_eq : (box27686_4_gram491_right.bind (run row27686Orientation.signs 32 0x82b6b253b3528640b398b586528664a585738273a65363726072408185419840864064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37175417031)) = box27686_4_gram493_run0 := by decide +kernel

private def box27686_4_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram493_run0.bind (run row27686Orientation.signs 9 0x82b6b253b3528640b398b586528664a58573))).map Grid.toRows)
private def box27686_4_gram493_run32 : Option (Grid 12) := box27686_4_gram493_run32Rows.map Grid.ofRows
private theorem box27686_4_gram493_run32_eq : (box27686_4_gram493_run0.bind (run row27686Orientation.signs 9 0x82b6b253b3528640b398b586528664a58573)) = box27686_4_gram493_run32 := by decide +kernel

private theorem box27686_4_gram493_run : box27686_4_gram491_right.bind (run row27686Orientation.signs 41 0x82b6b253b3528640b398b586528664a585738273a65363726072408185419840864064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37175417031) = box27686_4_gram493_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x82b6b253b3528640b398b586528664a585738273a65363726072408185419840864064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37175417031 box27686_4_gram493_run0_eq (box27686_4_gram493_run32_eq)

def box27686_4_gram493 : Tree 12 := .close 41 0x82b6b253b3528640b398b586528664a585738273a65363726072408185419840864064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37175417031
private theorem box27686_4_gram493_checked : box27686_4_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram493_run (by decide +kernel)

def box27686_4_gram491 : Tree 12 := .split 6 0x637276536372849032708073 1 7 (-27563401360259) box27686_4_gram492 box27686_4_gram493
private theorem box27686_4_gram491_checked : box27686_4_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram491_run box27686_4_gram491_left_eq box27686_4_gram491_right_eq box27686_4_gram492_checked box27686_4_gram493_checked

private def box27686_4_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram490_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a4817081408198319031803184903270864064a591838173807376536372607287a184a154a1a4817081408180318490918032709840b78384738173807376536372a37170313270))).map Grid.toRows)
private def box27686_4_gram494_run0 : Option (Grid 12) := box27686_4_gram494_run0Rows.map Grid.ofRows
private theorem box27686_4_gram494_run0_eq : (box27686_4_gram490_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a4817081408198319031803184903270864064a591838173807376536372607287a184a154a1a4817081408180318490918032709840b78384738173807376536372a37170313270)) = box27686_4_gram494_run0 := by decide +kernel

private def box27686_4_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram494_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a481708140819831))).map Grid.toRows)
private def box27686_4_gram494_run32 : Option (Grid 12) := box27686_4_gram494_run32Rows.map Grid.ofRows
private theorem box27686_4_gram494_run32_eq : (box27686_4_gram494_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a481708140819831)) = box27686_4_gram494_run32 := by decide +kernel

private def box27686_4_gram494_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram494_run32.bind (run row27686Orientation.signs 8 0x31203287218782b6b2767632b7816370))).map Grid.toRows)
private def box27686_4_gram494_run64 : Option (Grid 12) := box27686_4_gram494_run64Rows.map Grid.ofRows
private theorem box27686_4_gram494_run64_eq : (box27686_4_gram494_run32.bind (run row27686Orientation.signs 8 0x31203287218782b6b2767632b7816370)) = box27686_4_gram494_run64 := by decide +kernel

private theorem box27686_4_gram494_run : box27686_4_gram490_right.bind (run row27686Orientation.signs 72 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a4817081408198319031803184903270864064a591838173807376536372607287a184a154a1a4817081408180318490918032709840b78384738173807376536372a37170313270) = box27686_4_gram494_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a4817081408198319031803184903270864064a591838173807376536372607287a184a154a1a4817081408180318490918032709840b78384738173807376536372a37170313270 box27686_4_gram494_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a481708140819831 box27686_4_gram494_run32_eq (box27686_4_gram494_run64_eq))

def box27686_4_gram494 : Tree 12 := .close 72 0x31203287218782b6b2767632b7816370327086406387608764a5b193b1839183a65363726072763284a154a1a4817081803184903270864063b996b8b39864a58173a653637287a1a4817081408198319031803184903270864064a591838173807376536372607287a184a154a1a4817081408180318490918032709840b78384738173807376536372a37170313270
private theorem box27686_4_gram494_checked : box27686_4_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram490_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram494_run (by decide +kernel)

def box27686_4_gram490 : Tree 12 := .split 18 0x76536372708140818490327084a780737653637287a1708198308173807387a175a1a471 3 7 (95779963080124) box27686_4_gram491 box27686_4_gram494
private theorem box27686_4_gram490_checked : box27686_4_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram490_run box27686_4_gram490_left_eq box27686_4_gram490_right_eq box27686_4_gram491_checked box27686_4_gram494_checked

private theorem box27686_4_gram495_run : box27686_4_gram489_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram489_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram489_right

private def box27686_4_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram489_right 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram495_left : Option (Grid 12) := box27686_4_gram495_leftRows.map Grid.ofRows
private theorem box27686_4_gram495_left_eq : splitChild? row27686Orientation.signs box27686_4_gram489_right 0 0 3 7 (95779963080124) false = box27686_4_gram495_left := by decide +kernel

private def box27686_4_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram489_right 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram495_right : Option (Grid 12) := box27686_4_gram495_rightRows.map Grid.ofRows
private theorem box27686_4_gram495_right_eq : splitChild? row27686Orientation.signs box27686_4_gram489_right 0 0 3 7 (95779963080124) true = box27686_4_gram495_right := by decide +kernel

private def box27686_4_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram495_left.bind (run row27686Orientation.signs 1 0x8173))).map Grid.toRows)
private def box27686_4_gram496_run0 : Option (Grid 12) := box27686_4_gram496_run0Rows.map Grid.ofRows
private theorem box27686_4_gram496_run0_eq : (box27686_4_gram495_left.bind (run row27686Orientation.signs 1 0x8173)) = box27686_4_gram496_run0 := by decide +kernel

private theorem box27686_4_gram496_run : box27686_4_gram495_left.bind (run row27686Orientation.signs 1 0x8173) = box27686_4_gram496_run0 :=
  box27686_4_gram496_run0_eq

private def box27686_4_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram496_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram496_left : Option (Grid 12) := box27686_4_gram496_leftRows.map Grid.ofRows
private theorem box27686_4_gram496_left_eq : splitChild? row27686Orientation.signs box27686_4_gram496_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram496_left := by decide +kernel

private def box27686_4_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram496_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram496_right : Option (Grid 12) := box27686_4_gram496_rightRows.map Grid.ofRows
private theorem box27686_4_gram496_right_eq : splitChild? row27686Orientation.signs box27686_4_gram496_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram496_right := by decide +kernel

private def box27686_4_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram496_left.bind (run row27686Orientation.signs 20 0x98719741917481748493978391838173984387a184a1437184909180984084a743a78073a471a371))).map Grid.toRows)
private def box27686_4_gram497_run0 : Option (Grid 12) := box27686_4_gram497_run0Rows.map Grid.ofRows
private theorem box27686_4_gram497_run0_eq : (box27686_4_gram496_left.bind (run row27686Orientation.signs 20 0x98719741917481748493978391838173984387a184a1437184909180984084a743a78073a471a371)) = box27686_4_gram497_run0 := by decide +kernel

private theorem box27686_4_gram497_run : box27686_4_gram496_left.bind (run row27686Orientation.signs 20 0x98719741917481748493978391838173984387a184a1437184909180984084a743a78073a471a371) = box27686_4_gram497_run0 :=
  box27686_4_gram497_run0_eq

def box27686_4_gram497 : Tree 12 := .close 20 0x98719741917481748493978391838173984387a184a1437184909180984084a743a78073a471a371
private theorem box27686_4_gram497_checked : box27686_4_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram496_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram497_run (by decide +kernel)

private def box27686_4_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram496_right.bind (run row27686Orientation.signs 15 0x6072765363208473857153718490327098308073607275a1437140717031))).map Grid.toRows)
private def box27686_4_gram498_run0 : Option (Grid 12) := box27686_4_gram498_run0Rows.map Grid.ofRows
private theorem box27686_4_gram498_run0_eq : (box27686_4_gram496_right.bind (run row27686Orientation.signs 15 0x6072765363208473857153718490327098308073607275a1437140717031)) = box27686_4_gram498_run0 := by decide +kernel

private theorem box27686_4_gram498_run : box27686_4_gram496_right.bind (run row27686Orientation.signs 15 0x6072765363208473857153718490327098308073607275a1437140717031) = box27686_4_gram498_run0 :=
  box27686_4_gram498_run0_eq

private def box27686_4_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram498_run0 0 0 1 10 (51183144233002) false).map Grid.toRows)
private def box27686_4_gram498_left : Option (Grid 12) := box27686_4_gram498_leftRows.map Grid.ofRows
private theorem box27686_4_gram498_left_eq : splitChild? row27686Orientation.signs box27686_4_gram498_run0 0 0 1 10 (51183144233002) false = box27686_4_gram498_left := by decide +kernel

private def box27686_4_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram498_run0 0 0 1 10 (51183144233002) true).map Grid.toRows)
private def box27686_4_gram498_right : Option (Grid 12) := box27686_4_gram498_rightRows.map Grid.ofRows
private theorem box27686_4_gram498_right_eq : splitChild? row27686Orientation.signs box27686_4_gram498_run0 0 0 1 10 (51183144233002) true = box27686_4_gram498_right := by decide +kernel

private def box27686_4_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram498_left.bind (run row27686Orientation.signs 32 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073a6536372607284a150a1a0814081537164518490918098408640b3a843a764a561a5a685857382738173a0738073765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_4_gram499_run0 : Option (Grid 12) := box27686_4_gram499_run0Rows.map Grid.ofRows
private theorem box27686_4_gram499_run0_eq : (box27686_4_gram498_left.bind (run row27686Orientation.signs 32 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073a6536372607284a150a1a0814081537164518490918098408640b3a843a764a561a5a685857382738173a0738073765387a185a175a184a154a1a471a3716320)) = box27686_4_gram499_run0 := by decide +kernel

private def box27686_4_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram499_run0.bind (run row27686Orientation.signs 32 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073))).map Grid.toRows)
private def box27686_4_gram499_run32 : Option (Grid 12) := box27686_4_gram499_run32Rows.map Grid.ofRows
private theorem box27686_4_gram499_run32_eq : (box27686_4_gram499_run0.bind (run row27686Orientation.signs 32 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073)) = box27686_4_gram499_run32 := by decide +kernel

private def box27686_4_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram499_run32.bind (run row27686Orientation.signs 11 0x20b6b096b09560848073b563956396536453b2536072))).map Grid.toRows)
private def box27686_4_gram499_run64 : Option (Grid 12) := box27686_4_gram499_run64Rows.map Grid.ofRows
private theorem box27686_4_gram499_run64_eq : (box27686_4_gram499_run32.bind (run row27686Orientation.signs 11 0x20b6b096b09560848073b563956396536453b2536072)) = box27686_4_gram499_run64 := by decide +kernel

private theorem box27686_4_gram499_run : box27686_4_gram498_left.bind (run row27686Orientation.signs 75 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073a6536372607284a150a1a0814081537164518490918098408640b3a843a764a561a5a685857382738173a0738073765387a185a175a184a154a1a471a3716320) = box27686_4_gram499_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073a6536372607284a150a1a0814081537164518490918098408640b3a843a764a561a5a685857382738173a0738073765387a185a175a184a154a1a471a3716320 box27686_4_gram499_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073 box27686_4_gram499_run32_eq (box27686_4_gram499_run64_eq))

def box27686_4_gram499 : Tree 12 := .close 75 0x20b6b096b09560848073b563956396536453b2536072b062b3526352763284906490964096b8b398b09863876087b586528664a58265b283a65360726352763287a185a195419840864063a864a59183b08352735073a6536372607284a150a1a0814081537164518490918098408640b3a843a764a561a5a685857382738173a0738073765387a185a175a184a154a1a471a3716320
private theorem box27686_4_gram499_checked : box27686_4_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram499_run (by decide +kernel)

private def box27686_4_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram498_right.bind (run row27686Orientation.signs 32 0x528685768675763287a185a163a8a68585738273a6536352864064a5527381738073607287a185a184a15371645161a5a68585738173765387a185a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_4_gram500_run0 : Option (Grid 12) := box27686_4_gram500_run0Rows.map Grid.ofRows
private theorem box27686_4_gram500_run0_eq : (box27686_4_gram498_right.bind (run row27686Orientation.signs 32 0x528685768675763287a185a163a8a68585738273a6536352864064a5527381738073607287a185a184a15371645161a5a68585738173765387a185a175a154a1a471a3716320)) = box27686_4_gram500_run0 := by decide +kernel

private def box27686_4_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram500_run0.bind (run row27686Orientation.signs 3 0x528685768675))).map Grid.toRows)
private def box27686_4_gram500_run32 : Option (Grid 12) := box27686_4_gram500_run32Rows.map Grid.ofRows
private theorem box27686_4_gram500_run32_eq : (box27686_4_gram500_run0.bind (run row27686Orientation.signs 3 0x528685768675)) = box27686_4_gram500_run32 := by decide +kernel

private theorem box27686_4_gram500_run : box27686_4_gram498_right.bind (run row27686Orientation.signs 35 0x528685768675763287a185a163a8a68585738273a6536352864064a5527381738073607287a185a184a15371645161a5a68585738173765387a185a175a154a1a471a3716320) = box27686_4_gram500_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x528685768675763287a185a163a8a68585738273a6536352864064a5527381738073607287a185a184a15371645161a5a68585738173765387a185a175a154a1a471a3716320 box27686_4_gram500_run0_eq (box27686_4_gram500_run32_eq)

def box27686_4_gram500 : Tree 12 := .close 35 0x528685768675763287a185a163a8a68585738273a6536352864064a5527381738073607287a185a184a15371645161a5a68585738173765387a185a175a154a1a471a3716320
private theorem box27686_4_gram500_checked : box27686_4_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram498_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram500_run (by decide +kernel)

def box27686_4_gram498 : Tree 12 := .split 15 0x6072765363208473857153718490327098308073607275a1437140717031 1 10 (51183144233002) box27686_4_gram499 box27686_4_gram500
private theorem box27686_4_gram498_checked : box27686_4_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram498_run box27686_4_gram498_left_eq box27686_4_gram498_right_eq box27686_4_gram499_checked box27686_4_gram500_checked

def box27686_4_gram496 : Tree 12 := .split 1 0x8173 1 7 (-27563401360259) box27686_4_gram497 box27686_4_gram498
private theorem box27686_4_gram496_checked : box27686_4_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram495_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram496_run box27686_4_gram496_left_eq box27686_4_gram496_right_eq box27686_4_gram497_checked box27686_4_gram498_checked

private def box27686_4_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram495_right.bind (run row27686Orientation.signs 14 0x4081849084738173807387a1918098309230b7838173807370313270))).map Grid.toRows)
private def box27686_4_gram501_run0 : Option (Grid 12) := box27686_4_gram501_run0Rows.map Grid.ofRows
private theorem box27686_4_gram501_run0_eq : (box27686_4_gram495_right.bind (run row27686Orientation.signs 14 0x4081849084738173807387a1918098309230b7838173807370313270)) = box27686_4_gram501_run0 := by decide +kernel

private theorem box27686_4_gram501_run : box27686_4_gram495_right.bind (run row27686Orientation.signs 14 0x4081849084738173807387a1918098309230b7838173807370313270) = box27686_4_gram501_run0 :=
  box27686_4_gram501_run0_eq

private def box27686_4_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram501_run0 0 0 1 7 (-27563401360259) false).map Grid.toRows)
private def box27686_4_gram501_left : Option (Grid 12) := box27686_4_gram501_leftRows.map Grid.ofRows
private theorem box27686_4_gram501_left_eq : splitChild? row27686Orientation.signs box27686_4_gram501_run0 0 0 1 7 (-27563401360259) false = box27686_4_gram501_left := by decide +kernel

private def box27686_4_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram501_run0 0 0 1 7 (-27563401360259) true).map Grid.toRows)
private def box27686_4_gram501_right : Option (Grid 12) := box27686_4_gram501_rightRows.map Grid.ofRows
private theorem box27686_4_gram501_right_eq : splitChild? row27686Orientation.signs box27686_4_gram501_run0 0 0 1 7 (-27563401360259) true = box27686_4_gram501_right := by decide +kernel

private def box27686_4_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram501_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490))).map Grid.toRows)
private def box27686_4_gram502_run0 : Option (Grid 12) := box27686_4_gram502_run0Rows.map Grid.ofRows
private theorem box27686_4_gram502_run0_eq : (box27686_4_gram501_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490)) = box27686_4_gram502_run0 := by decide +kernel

private theorem box27686_4_gram502_run : box27686_4_gram501_left.bind (run row27686Orientation.signs 6 0x8731817487a184a1a4718490) = box27686_4_gram502_run0 :=
  box27686_4_gram502_run0_eq

def box27686_4_gram502 : Tree 12 := .close 6 0x8731817487a184a1a4718490
private theorem box27686_4_gram502_checked : box27686_4_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram501_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram502_run (by decide +kernel)

private def box27686_4_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram501_right.bind (run row27686Orientation.signs 24 0x6072765363206072b183b083217376536372408185715371645184903270b3a8a073807375a184a1a4715471a3717031))).map Grid.toRows)
private def box27686_4_gram503_run0 : Option (Grid 12) := box27686_4_gram503_run0Rows.map Grid.ofRows
private theorem box27686_4_gram503_run0_eq : (box27686_4_gram501_right.bind (run row27686Orientation.signs 24 0x6072765363206072b183b083217376536372408185715371645184903270b3a8a073807375a184a1a4715471a3717031)) = box27686_4_gram503_run0 := by decide +kernel

private theorem box27686_4_gram503_run : box27686_4_gram501_right.bind (run row27686Orientation.signs 24 0x6072765363206072b183b083217376536372408185715371645184903270b3a8a073807375a184a1a4715471a3717031) = box27686_4_gram503_run0 :=
  box27686_4_gram503_run0_eq

private def box27686_4_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram503_run0 0 0 1 10 (51183144233002) false).map Grid.toRows)
private def box27686_4_gram503_left : Option (Grid 12) := box27686_4_gram503_leftRows.map Grid.ofRows
private theorem box27686_4_gram503_left_eq : splitChild? row27686Orientation.signs box27686_4_gram503_run0 0 0 1 10 (51183144233002) false = box27686_4_gram503_left := by decide +kernel

private def box27686_4_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram503_run0 0 0 1 10 (51183144233002) true).map Grid.toRows)
private def box27686_4_gram503_right : Option (Grid 12) := box27686_4_gram503_rightRows.map Grid.ofRows
private theorem box27686_4_gram503_right_eq : splitChild? row27686Orientation.signs box27686_4_gram503_run0 0 0 1 10 (51183144233002) true = box27686_4_gram503_right := by decide +kernel

private def box27686_4_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram503_left.bind (run row27686Orientation.signs 32 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a081708140815371645195419731903192a084909840864064a561a5a685a974b193a98397839183857382738173a0738073a653765387a185a175a184a154a1a081a471a371a2716320))).map Grid.toRows)
private def box27686_4_gram504_run0 : Option (Grid 12) := box27686_4_gram504_run0Rows.map Grid.ofRows
private theorem box27686_4_gram504_run0_eq : (box27686_4_gram503_left.bind (run row27686Orientation.signs 32 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a081708140815371645195419731903192a084909840864064a561a5a685a974b193a98397839183857382738173a0738073a653765387a185a175a184a154a1a081a471a371a2716320)) = box27686_4_gram504_run0 := by decide +kernel

private def box27686_4_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram504_run0.bind (run row27686Orientation.signs 32 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a0817081408153716451))).map Grid.toRows)
private def box27686_4_gram504_run32 : Option (Grid 12) := box27686_4_gram504_run32Rows.map Grid.ofRows
private theorem box27686_4_gram504_run32_eq : (box27686_4_gram504_run0.bind (run row27686Orientation.signs 32 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a0817081408153716451)) = box27686_4_gram504_run32 := by decide +kernel

private def box27686_4_gram504_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram504_run32.bind (run row27686Orientation.signs 14 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1))).map Grid.toRows)
private def box27686_4_gram504_run64 : Option (Grid 12) := box27686_4_gram504_run64Rows.map Grid.ofRows
private theorem box27686_4_gram504_run64_eq : (box27686_4_gram504_run32.bind (run row27686Orientation.signs 14 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1)) = box27686_4_gram504_run64 := by decide +kernel

private theorem box27686_4_gram504_run : box27686_4_gram503_left.bind (run row27686Orientation.signs 78 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a081708140815371645195419731903192a084909840864064a561a5a685a974b193a98397839183857382738173a0738073a653765387a185a175a184a154a1a081a471a371a2716320) = box27686_4_gram504_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a081708140815371645195419731903192a084909840864064a561a5a685a974b193a98397839183857382738173a0738073a653765387a185a175a184a154a1a081a471a371a2716320 box27686_4_gram504_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a0817081408153716451 box27686_4_gram504_run32_eq (box27686_4_gram504_run64_eq))

def box27686_4_gram504 : Tree 12 := .close 78 0x8640642086b996b860b8b098428782b664a56072b062763254a142a1a48170814081a6908490637096509840864063b960a996b8b398b29764a5a974978380735073a65376536372607287a184a150a1b781a081708140815371645195419731903192a084909840864064a561a5a685a974b193a98397839183857382738173a0738073a653765387a185a175a184a154a1a081a471a371a2716320
private theorem box27686_4_gram504_checked : box27686_4_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram504_run (by decide +kernel)

private def box27686_4_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram503_right.bind (run row27686Orientation.signs 32 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783918360726451984086407653607284a1a0814081547153716451849064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320))).map Grid.toRows)
private def box27686_4_gram505_run0 : Option (Grid 12) := box27686_4_gram505_run0Rows.map Grid.ofRows
private theorem box27686_4_gram505_run0_eq : (box27686_4_gram503_right.bind (run row27686Orientation.signs 32 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783918360726451984086407653607284a1a0814081547153716451849064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320)) = box27686_4_gram505_run0 := by decide +kernel

private def box27686_4_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram505_run0.bind (run row27686Orientation.signs 16 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783))).map Grid.toRows)
private def box27686_4_gram505_run32 : Option (Grid 12) := box27686_4_gram505_run32Rows.map Grid.ofRows
private theorem box27686_4_gram505_run32_eq : (box27686_4_gram505_run0.bind (run row27686Orientation.signs 16 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783)) = box27686_4_gram505_run32 := by decide +kernel

private theorem box27686_4_gram505_run : box27686_4_gram503_right.bind (run row27686Orientation.signs 48 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783918360726451984086407653607284a1a0814081547153716451849064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320) = box27686_4_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783918360726451984086407653607284a1a0814081547153716451849064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320 box27686_4_gram505_run0_eq (box27686_4_gram505_run32_eq)

def box27686_4_gram505 : Tree 12 := .close 48 0x98b6967586759653765363727632954196b863a8a6908640632096b8a9749783918360726451984086407653607284a1a0814081547153716451849064a561a5a685a983857381738073a653765387a185a175a184a154a1a471a37186406320
private theorem box27686_4_gram505_checked : box27686_4_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram503_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram505_run (by decide +kernel)

def box27686_4_gram503 : Tree 12 := .split 24 0x6072765363206072b183b083217376536372408185715371645184903270b3a8a073807375a184a1a4715471a3717031 1 10 (51183144233002) box27686_4_gram504 box27686_4_gram505
private theorem box27686_4_gram503_checked : box27686_4_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram503_run box27686_4_gram503_left_eq box27686_4_gram503_right_eq box27686_4_gram504_checked box27686_4_gram505_checked

def box27686_4_gram501 : Tree 12 := .split 14 0x4081849084738173807387a1918098309230b7838173807370313270 1 7 (-27563401360259) box27686_4_gram502 box27686_4_gram503
private theorem box27686_4_gram501_checked : box27686_4_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram495_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram501_run box27686_4_gram501_left_eq box27686_4_gram501_right_eq box27686_4_gram502_checked box27686_4_gram503_checked

def box27686_4_gram495 : Tree 12 := .split 0 0x0 3 7 (95779963080124) box27686_4_gram496 box27686_4_gram501
private theorem box27686_4_gram495_checked : box27686_4_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram495_run box27686_4_gram495_left_eq box27686_4_gram495_right_eq box27686_4_gram496_checked box27686_4_gram501_checked

def box27686_4_gram489 : Tree 12 := .split 2 0x70818073 1 10 (39373272796630) box27686_4_gram490 box27686_4_gram495
private theorem box27686_4_gram489_checked : box27686_4_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram489_run box27686_4_gram489_left_eq box27686_4_gram489_right_eq box27686_4_gram490_checked box27686_4_gram495_checked

def box27686_4_gram487 : Tree 12 := .split 2 0x84934371 1 7 (-39373272796631) box27686_4_gram488 box27686_4_gram489
theorem box27686_4_gram487_checked : box27686_4_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram469_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram487_run box27686_4_gram487_left_eq box27686_4_gram487_right_eq box27686_4_gram488_checked box27686_4_gram489_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
