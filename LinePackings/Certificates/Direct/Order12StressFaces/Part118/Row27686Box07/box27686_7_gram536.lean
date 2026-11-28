module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram535_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_7_gram536_run0 : Option (Grid 12) := box27686_7_gram536_run0Rows.map Grid.ofRows
private theorem box27686_7_gram536_run0_eq : (box27686_7_gram535_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_7_gram536_run0 := by decide +kernel

private theorem box27686_7_gram536_run : box27686_7_gram535_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_7_gram536_run0 :=
  box27686_7_gram536_run0_eq

private def box27686_7_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram536_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
private def box27686_7_gram536_left : Option (Grid 12) := box27686_7_gram536_leftRows.map Grid.ofRows
private theorem box27686_7_gram536_left_eq : splitChild? row27686Orientation.signs box27686_7_gram536_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram536_left := by decide +kernel

private def box27686_7_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram536_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
private def box27686_7_gram536_right : Option (Grid 12) := box27686_7_gram536_rightRows.map Grid.ofRows
private theorem box27686_7_gram536_right_eq : splitChild? row27686Orientation.signs box27686_7_gram536_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram536_right := by decide +kernel

private def box27686_7_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram536_left.bind (run row27686Orientation.signs 16 0xa8718741849071848174408184718741849084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_7_gram537_run0 : Option (Grid 12) := box27686_7_gram537_run0Rows.map Grid.ofRows
private theorem box27686_7_gram537_run0_eq : (box27686_7_gram536_left.bind (run row27686Orientation.signs 16 0xa8718741849071848174408184718741849084a78493807387a1a47143717031)) = box27686_7_gram537_run0 := by decide +kernel

private theorem box27686_7_gram537_run : box27686_7_gram536_left.bind (run row27686Orientation.signs 16 0xa8718741849071848174408184718741849084a78493807387a1a47143717031) = box27686_7_gram537_run0 :=
  box27686_7_gram537_run0_eq

def box27686_7_gram537 : Tree 12 := .close 16 0xa8718741849071848174408184718741849084a78493807387a1a47143717031
private theorem box27686_7_gram537_checked : box27686_7_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram537_run (by decide +kernel)

private def box27686_7_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram536_right.bind (run row27686Orientation.signs 7 0x3210217321303210217332707031))).map Grid.toRows)
private def box27686_7_gram538_run0 : Option (Grid 12) := box27686_7_gram538_run0Rows.map Grid.ofRows
private theorem box27686_7_gram538_run0_eq : (box27686_7_gram536_right.bind (run row27686Orientation.signs 7 0x3210217321303210217332707031)) = box27686_7_gram538_run0 := by decide +kernel

private theorem box27686_7_gram538_run : box27686_7_gram536_right.bind (run row27686Orientation.signs 7 0x3210217321303210217332707031) = box27686_7_gram538_run0 :=
  box27686_7_gram538_run0_eq

private def box27686_7_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram538_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram538_left : Option (Grid 12) := box27686_7_gram538_leftRows.map Grid.ofRows
private theorem box27686_7_gram538_left_eq : splitChild? row27686Orientation.signs box27686_7_gram538_run0 0 0 1 10 (40853768433245) false = box27686_7_gram538_left := by decide +kernel

private def box27686_7_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram538_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram538_right : Option (Grid 12) := box27686_7_gram538_rightRows.map Grid.ofRows
private theorem box27686_7_gram538_right_eq : splitChild? row27686Orientation.signs box27686_7_gram538_run0 0 0 1 10 (40853768433245) true = box27686_7_gram538_right := by decide +kernel

private def box27686_7_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram538_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471))).map Grid.toRows)
private def box27686_7_gram539_run0 : Option (Grid 12) := box27686_7_gram539_run0Rows.map Grid.ofRows
private theorem box27686_7_gram539_run0_eq : (box27686_7_gram538_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471)) = box27686_7_gram539_run0 := by decide +kernel

private theorem box27686_7_gram539_run : box27686_7_gram538_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471) = box27686_7_gram539_run0 :=
  box27686_7_gram539_run0_eq

private def box27686_7_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram539_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram539_left : Option (Grid 12) := box27686_7_gram539_leftRows.map Grid.ofRows
private theorem box27686_7_gram539_left_eq : splitChild? row27686Orientation.signs box27686_7_gram539_run0 0 0 3 7 (72573870776630) false = box27686_7_gram539_left := by decide +kernel

private def box27686_7_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram539_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram539_right : Option (Grid 12) := box27686_7_gram539_rightRows.map Grid.ofRows
private theorem box27686_7_gram539_right_eq : splitChild? row27686Orientation.signs box27686_7_gram539_run0 0 0 3 7 (72573870776630) true = box27686_7_gram539_right := by decide +kernel

private def box27686_7_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram539_left.bind (run row27686Orientation.signs 32 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a481408184909840213032108173807376536372703287a184a14081849098302130321084a7b783b18381738073765387a1213063203210b3a8817321736072a3717031))).map Grid.toRows)
private def box27686_7_gram540_run0 : Option (Grid 12) := box27686_7_gram540_run0Rows.map Grid.ofRows
private theorem box27686_7_gram540_run0_eq : (box27686_7_gram539_left.bind (run row27686Orientation.signs 32 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a481408184909840213032108173807376536372703287a184a14081849098302130321084a7b783b18381738073765387a1213063203210b3a8817321736072a3717031)) = box27686_7_gram540_run0 := by decide +kernel

private def box27686_7_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram540_run0.bind (run row27686Orientation.signs 32 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a4814081))).map Grid.toRows)
private def box27686_7_gram540_run32 : Option (Grid 12) := box27686_7_gram540_run32Rows.map Grid.ofRows
private theorem box27686_7_gram540_run32_eq : (box27686_7_gram540_run0.bind (run row27686Orientation.signs 32 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a4814081)) = box27686_7_gram540_run32 := by decide +kernel

private def box27686_7_gram540_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram540_run32.bind (run row27686Orientation.signs 6 0x328782b6b276867363727632))).map Grid.toRows)
private def box27686_7_gram540_run64 : Option (Grid 12) := box27686_7_gram540_run64Rows.map Grid.ofRows
private theorem box27686_7_gram540_run64_eq : (box27686_7_gram540_run32.bind (run row27686Orientation.signs 6 0x328782b6b276867363727632)) = box27686_7_gram540_run64 := by decide +kernel

private theorem box27686_7_gram540_run : box27686_7_gram539_left.bind (run row27686Orientation.signs 70 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a481408184909840213032108173807376536372703287a184a14081849098302130321084a7b783b18381738073765387a1213063203210b3a8817321736072a3717031) = box27686_7_gram540_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a481408184909840213032108173807376536372703287a184a14081849098302130321084a7b783b18381738073765387a1213063203210b3a8817321736072a3717031 box27686_7_gram540_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a4814081 box27686_7_gram540_run32_eq (box27686_7_gram540_run64_eq))

def box27686_7_gram540 : Tree 12 := .close 70 0x328782b6b276867363727632b7816387b184637276326371849098403210618763727632408184902130321063b996b8984086402130321064a58073a6536372703287a184a154a1a481408184909840213032108173807376536372703287a184a14081849098302130321084a7b783b18381738073765387a1213063203210b3a8817321736072a3717031
private theorem box27686_7_gram540_checked : box27686_7_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram539_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram540_run (by decide +kernel)

private def box27686_7_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram539_right.bind (run row27686Orientation.signs 21 0x637284903210765363724081849098302130321084a7817380737653637221303210b3a82173a3717031))).map Grid.toRows)
private def box27686_7_gram541_run0 : Option (Grid 12) := box27686_7_gram541_run0Rows.map Grid.ofRows
private theorem box27686_7_gram541_run0_eq : (box27686_7_gram539_right.bind (run row27686Orientation.signs 21 0x637284903210765363724081849098302130321084a7817380737653637221303210b3a82173a3717031)) = box27686_7_gram541_run0 := by decide +kernel

private theorem box27686_7_gram541_run : box27686_7_gram539_right.bind (run row27686Orientation.signs 21 0x637284903210765363724081849098302130321084a7817380737653637221303210b3a82173a3717031) = box27686_7_gram541_run0 :=
  box27686_7_gram541_run0_eq

private def box27686_7_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram541_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram541_left : Option (Grid 12) := box27686_7_gram541_leftRows.map Grid.ofRows
private theorem box27686_7_gram541_left_eq : splitChild? row27686Orientation.signs box27686_7_gram541_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram541_left := by decide +kernel

private def box27686_7_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram541_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram541_right : Option (Grid 12) := box27686_7_gram541_rightRows.map Grid.ofRows
private theorem box27686_7_gram541_right_eq : splitChild? row27686Orientation.signs box27686_7_gram541_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram541_right := by decide +kernel

private def box27686_7_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram541_left.bind (run row27686Orientation.signs 8 0xa871874171848174817387a184a1a471))).map Grid.toRows)
private def box27686_7_gram542_run0 : Option (Grid 12) := box27686_7_gram542_run0Rows.map Grid.ofRows
private theorem box27686_7_gram542_run0_eq : (box27686_7_gram541_left.bind (run row27686Orientation.signs 8 0xa871874171848174817387a184a1a471)) = box27686_7_gram542_run0 := by decide +kernel

private theorem box27686_7_gram542_run : box27686_7_gram541_left.bind (run row27686Orientation.signs 8 0xa871874171848174817387a184a1a471) = box27686_7_gram542_run0 :=
  box27686_7_gram542_run0_eq

def box27686_7_gram542 : Tree 12 := .close 8 0xa871874171848174817387a184a1a471
private theorem box27686_7_gram542_checked : box27686_7_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram542_run (by decide +kernel)

private def box27686_7_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram541_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_7_gram543_run0 : Option (Grid 12) := box27686_7_gram543_run0Rows.map Grid.ofRows
private theorem box27686_7_gram543_run0_eq : (box27686_7_gram541_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031)) = box27686_7_gram543_run0 := by decide +kernel

private def box27686_7_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram543_run0.bind (run row27686Orientation.signs 19 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073))).map Grid.toRows)
private def box27686_7_gram543_run32 : Option (Grid 12) := box27686_7_gram543_run32Rows.map Grid.ofRows
private theorem box27686_7_gram543_run32_eq : (box27686_7_gram543_run0.bind (run row27686Orientation.signs 19 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073)) = box27686_7_gram543_run32 := by decide +kernel

private theorem box27686_7_gram543_run : box27686_7_gram541_right.bind (run row27686Orientation.signs 51 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031) = box27686_7_gram543_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031 box27686_7_gram543_run0_eq (box27686_7_gram543_run32_eq)

def box27686_7_gram543 : Tree 12 := .close 51 0x31203287218782b6b25387a1537186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031
private theorem box27686_7_gram543_checked : box27686_7_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram543_run (by decide +kernel)

def box27686_7_gram541 : Tree 12 := .split 21 0x637284903210765363724081849098302130321084a7817380737653637221303210b3a82173a3717031 1 7 (-29110064266603) box27686_7_gram542 box27686_7_gram543
private theorem box27686_7_gram541_checked : box27686_7_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram541_run box27686_7_gram541_left_eq box27686_7_gram541_right_eq box27686_7_gram542_checked box27686_7_gram543_checked

def box27686_7_gram539 : Tree 12 := .split 5 0x7653637287a175a1a471 3 7 (72573870776630) box27686_7_gram540 box27686_7_gram541
private theorem box27686_7_gram539_checked : box27686_7_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram538_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram539_run box27686_7_gram539_left_eq box27686_7_gram539_right_eq box27686_7_gram540_checked box27686_7_gram541_checked

private def box27686_7_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram538_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram544_run0 : Option (Grid 12) := box27686_7_gram544_run0Rows.map Grid.ofRows
private theorem box27686_7_gram544_run0_eq : (box27686_7_gram538_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram544_run0 := by decide +kernel

private theorem box27686_7_gram544_run : box27686_7_gram538_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram544_run0 :=
  box27686_7_gram544_run0_eq

private def box27686_7_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram544_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram544_left : Option (Grid 12) := box27686_7_gram544_leftRows.map Grid.ofRows
private theorem box27686_7_gram544_left_eq : splitChild? row27686Orientation.signs box27686_7_gram544_run0 0 0 3 7 (72573870776630) false = box27686_7_gram544_left := by decide +kernel

private def box27686_7_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram544_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram544_right : Option (Grid 12) := box27686_7_gram544_rightRows.map Grid.ofRows
private theorem box27686_7_gram544_right_eq : splitChild? row27686Orientation.signs box27686_7_gram544_run0 0 0 3 7 (72573870776630) true = box27686_7_gram544_right := by decide +kernel

private def box27686_7_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram544_left.bind (run row27686Orientation.signs 21 0x765363203210978382739830213032102130321087a12130321081738073703287a12130321081732173))).map Grid.toRows)
private def box27686_7_gram545_run0 : Option (Grid 12) := box27686_7_gram545_run0Rows.map Grid.ofRows
private theorem box27686_7_gram545_run0_eq : (box27686_7_gram544_left.bind (run row27686Orientation.signs 21 0x765363203210978382739830213032102130321087a12130321081738073703287a12130321081732173)) = box27686_7_gram545_run0 := by decide +kernel

private theorem box27686_7_gram545_run : box27686_7_gram544_left.bind (run row27686Orientation.signs 21 0x765363203210978382739830213032102130321087a12130321081738073703287a12130321081732173) = box27686_7_gram545_run0 :=
  box27686_7_gram545_run0_eq

private def box27686_7_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram545_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram545_left : Option (Grid 12) := box27686_7_gram545_leftRows.map Grid.ofRows
private theorem box27686_7_gram545_left_eq : splitChild? row27686Orientation.signs box27686_7_gram545_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram545_left := by decide +kernel

private def box27686_7_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram545_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram545_right : Option (Grid 12) := box27686_7_gram545_rightRows.map Grid.ofRows
private theorem box27686_7_gram545_right_eq : splitChild? row27686Orientation.signs box27686_7_gram545_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram545_right := by decide +kernel

private def box27686_7_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram545_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173))).map Grid.toRows)
private def box27686_7_gram546_run0 : Option (Grid 12) := box27686_7_gram546_run0Rows.map Grid.ofRows
private theorem box27686_7_gram546_run0_eq : (box27686_7_gram545_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173)) = box27686_7_gram546_run0 := by decide +kernel

private theorem box27686_7_gram546_run : box27686_7_gram545_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173) = box27686_7_gram546_run0 :=
  box27686_7_gram546_run0_eq

def box27686_7_gram546 : Tree 12 := .close 14 0x9871974171949174819397839183817387a198719731917491738173
private theorem box27686_7_gram546_checked : box27686_7_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram546_run (by decide +kernel)

private def box27686_7_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram545_right.bind (run row27686Orientation.signs 32 0x31202186617582658673857382735263618286726352763287a185712130321063a886a5a6858573827352738173a6538672635287a1857153712130632032105273817321737653607275a1a3715371))).map Grid.toRows)
private def box27686_7_gram547_run0 : Option (Grid 12) := box27686_7_gram547_run0Rows.map Grid.ofRows
private theorem box27686_7_gram547_run0_eq : (box27686_7_gram545_right.bind (run row27686Orientation.signs 32 0x31202186617582658673857382735263618286726352763287a185712130321063a886a5a6858573827352738173a6538672635287a1857153712130632032105273817321737653607275a1a3715371)) = box27686_7_gram547_run0 := by decide +kernel

private def box27686_7_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram547_run0.bind (run row27686Orientation.signs 8 0x31202186617582658673857382735263))).map Grid.toRows)
private def box27686_7_gram547_run32 : Option (Grid 12) := box27686_7_gram547_run32Rows.map Grid.ofRows
private theorem box27686_7_gram547_run32_eq : (box27686_7_gram547_run0.bind (run row27686Orientation.signs 8 0x31202186617582658673857382735263)) = box27686_7_gram547_run32 := by decide +kernel

private theorem box27686_7_gram547_run : box27686_7_gram545_right.bind (run row27686Orientation.signs 40 0x31202186617582658673857382735263618286726352763287a185712130321063a886a5a6858573827352738173a6538672635287a1857153712130632032105273817321737653607275a1a3715371) = box27686_7_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x31202186617582658673857382735263618286726352763287a185712130321063a886a5a6858573827352738173a6538672635287a1857153712130632032105273817321737653607275a1a3715371 box27686_7_gram547_run0_eq (box27686_7_gram547_run32_eq)

def box27686_7_gram547 : Tree 12 := .close 40 0x31202186617582658673857382735263618286726352763287a185712130321063a886a5a6858573827352738173a6538672635287a1857153712130632032105273817321737653607275a1a3715371
private theorem box27686_7_gram547_checked : box27686_7_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram547_run (by decide +kernel)

def box27686_7_gram545 : Tree 12 := .split 21 0x765363203210978382739830213032102130321087a12130321081738073703287a12130321081732173 1 7 (-29110064266603) box27686_7_gram546 box27686_7_gram547
private theorem box27686_7_gram545_checked : box27686_7_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram545_run box27686_7_gram545_left_eq box27686_7_gram545_right_eq box27686_7_gram546_checked box27686_7_gram547_checked

private def box27686_7_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram544_right.bind (run row27686Orientation.signs 3 0x978398308073))).map Grid.toRows)
private def box27686_7_gram548_run0 : Option (Grid 12) := box27686_7_gram548_run0Rows.map Grid.ofRows
private theorem box27686_7_gram548_run0_eq : (box27686_7_gram544_right.bind (run row27686Orientation.signs 3 0x978398308073)) = box27686_7_gram548_run0 := by decide +kernel

private theorem box27686_7_gram548_run : box27686_7_gram544_right.bind (run row27686Orientation.signs 3 0x978398308073) = box27686_7_gram548_run0 :=
  box27686_7_gram548_run0_eq

private def box27686_7_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram548_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram548_left : Option (Grid 12) := box27686_7_gram548_leftRows.map Grid.ofRows
private theorem box27686_7_gram548_left_eq : splitChild? row27686Orientation.signs box27686_7_gram548_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram548_left := by decide +kernel

private def box27686_7_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram548_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram548_right : Option (Grid 12) := box27686_7_gram548_rightRows.map Grid.ofRows
private theorem box27686_7_gram548_right_eq : splitChild? row27686Orientation.signs box27686_7_gram548_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram548_right := by decide +kernel

private def box27686_7_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram548_left.bind (run row27686Orientation.signs 17 0x87a1879197419174819397839183817387a198719731918091748173807387a17031))).map Grid.toRows)
private def box27686_7_gram549_run0 : Option (Grid 12) := box27686_7_gram549_run0Rows.map Grid.ofRows
private theorem box27686_7_gram549_run0_eq : (box27686_7_gram548_left.bind (run row27686Orientation.signs 17 0x87a1879197419174819397839183817387a198719731918091748173807387a17031)) = box27686_7_gram549_run0 := by decide +kernel

private theorem box27686_7_gram549_run : box27686_7_gram548_left.bind (run row27686Orientation.signs 17 0x87a1879197419174819397839183817387a198719731918091748173807387a17031) = box27686_7_gram549_run0 :=
  box27686_7_gram549_run0_eq

def box27686_7_gram549 : Tree 12 := .close 17 0x87a1879197419174819397839183817387a198719731918091748173807387a17031
private theorem box27686_7_gram549_checked : box27686_7_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram549_run (by decide +kernel)

private def box27686_7_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram548_right.bind (run row27686Orientation.signs 17 0x607281737653637287a18571321053712130321081732173765375a1537170316320))).map Grid.toRows)
private def box27686_7_gram550_run0 : Option (Grid 12) := box27686_7_gram550_run0Rows.map Grid.ofRows
private theorem box27686_7_gram550_run0_eq : (box27686_7_gram548_right.bind (run row27686Orientation.signs 17 0x607281737653637287a18571321053712130321081732173765375a1537170316320)) = box27686_7_gram550_run0 := by decide +kernel

private theorem box27686_7_gram550_run : box27686_7_gram548_right.bind (run row27686Orientation.signs 17 0x607281737653637287a18571321053712130321081732173765375a1537170316320) = box27686_7_gram550_run0 :=
  box27686_7_gram550_run0_eq

private def box27686_7_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram550_run0 0 0 1 10 (52597472599888) false).map Grid.toRows)
private def box27686_7_gram550_left : Option (Grid 12) := box27686_7_gram550_leftRows.map Grid.ofRows
private theorem box27686_7_gram550_left_eq : splitChild? row27686Orientation.signs box27686_7_gram550_run0 0 0 1 10 (52597472599888) false = box27686_7_gram550_left := by decide +kernel

private def box27686_7_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram550_run0 0 0 1 10 (52597472599888) true).map Grid.toRows)
private def box27686_7_gram550_right : Option (Grid 12) := box27686_7_gram550_rightRows.map Grid.ofRows
private theorem box27686_7_gram550_right_eq : splitChild? row27686Orientation.signs box27686_7_gram550_run0 0 0 1 10 (52597472599888) true = box27686_7_gram550_right := by decide +kernel

private def box27686_7_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram550_left.bind (run row27686Orientation.signs 24 0x85628652528682658673827352736352763287a1537163a886a5a685857352738173a653765387a185a175a1a3716320))).map Grid.toRows)
private def box27686_7_gram551_run0 : Option (Grid 12) := box27686_7_gram551_run0Rows.map Grid.ofRows
private theorem box27686_7_gram551_run0_eq : (box27686_7_gram550_left.bind (run row27686Orientation.signs 24 0x85628652528682658673827352736352763287a1537163a886a5a685857352738173a653765387a185a175a1a3716320)) = box27686_7_gram551_run0 := by decide +kernel

private theorem box27686_7_gram551_run : box27686_7_gram550_left.bind (run row27686Orientation.signs 24 0x85628652528682658673827352736352763287a1537163a886a5a685857352738173a653765387a185a175a1a3716320) = box27686_7_gram551_run0 :=
  box27686_7_gram551_run0_eq

def box27686_7_gram551 : Tree 12 := .close 24 0x85628652528682658673827352736352763287a1537163a886a5a685857352738173a653765387a185a175a1a3716320
private theorem box27686_7_gram551_checked : box27686_7_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram551_run (by decide +kernel)

private def box27686_7_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram550_right.bind (run row27686Orientation.signs 16 0x85628652528686a58265857382735273a653635287a185a15371527375a1a371))).map Grid.toRows)
private def box27686_7_gram552_run0 : Option (Grid 12) := box27686_7_gram552_run0Rows.map Grid.ofRows
private theorem box27686_7_gram552_run0_eq : (box27686_7_gram550_right.bind (run row27686Orientation.signs 16 0x85628652528686a58265857382735273a653635287a185a15371527375a1a371)) = box27686_7_gram552_run0 := by decide +kernel

private theorem box27686_7_gram552_run : box27686_7_gram550_right.bind (run row27686Orientation.signs 16 0x85628652528686a58265857382735273a653635287a185a15371527375a1a371) = box27686_7_gram552_run0 :=
  box27686_7_gram552_run0_eq

def box27686_7_gram552 : Tree 12 := .close 16 0x85628652528686a58265857382735273a653635287a185a15371527375a1a371
private theorem box27686_7_gram552_checked : box27686_7_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram550_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram552_run (by decide +kernel)

def box27686_7_gram550 : Tree 12 := .split 17 0x607281737653637287a18571321053712130321081732173765375a1537170316320 1 10 (52597472599888) box27686_7_gram551 box27686_7_gram552
private theorem box27686_7_gram550_checked : box27686_7_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram548_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram550_run box27686_7_gram550_left_eq box27686_7_gram550_right_eq box27686_7_gram551_checked box27686_7_gram552_checked

def box27686_7_gram548 : Tree 12 := .split 3 0x978398308073 1 7 (-29110064266603) box27686_7_gram549 box27686_7_gram550
private theorem box27686_7_gram548_checked : box27686_7_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram548_run box27686_7_gram548_left_eq box27686_7_gram548_right_eq box27686_7_gram549_checked box27686_7_gram550_checked

def box27686_7_gram544 : Tree 12 := .split 1 0x75a1 3 7 (72573870776630) box27686_7_gram545 box27686_7_gram548
private theorem box27686_7_gram544_checked : box27686_7_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram538_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram544_run box27686_7_gram544_left_eq box27686_7_gram544_right_eq box27686_7_gram545_checked box27686_7_gram548_checked

def box27686_7_gram538 : Tree 12 := .split 7 0x3210217321303210217332707031 1 10 (40853768433245) box27686_7_gram539 box27686_7_gram544
private theorem box27686_7_gram538_checked : box27686_7_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram536_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram538_run box27686_7_gram538_left_eq box27686_7_gram538_right_eq box27686_7_gram539_checked box27686_7_gram544_checked

def box27686_7_gram536 : Tree 12 := .split 2 0x98308073 1 7 (-40853768433246) box27686_7_gram537 box27686_7_gram538
theorem box27686_7_gram536_checked : box27686_7_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram535_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram536_run box27686_7_gram536_left_eq box27686_7_gram536_right_eq box27686_7_gram537_checked box27686_7_gram538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
