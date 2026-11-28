module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram497_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_5_gram498_run0 : Option (Grid 12) := box27686_5_gram498_run0Rows.map Grid.ofRows
private theorem box27686_5_gram498_run0_eq : (box27686_5_gram497_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_5_gram498_run0 := by decide +kernel

private theorem box27686_5_gram498_run : box27686_5_gram497_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_5_gram498_run0 :=
  box27686_5_gram498_run0_eq

private def box27686_5_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram498_run0 0 0 1 7 (-39866347068119) false).map Grid.toRows)
private def box27686_5_gram498_left : Option (Grid 12) := box27686_5_gram498_leftRows.map Grid.ofRows
private theorem box27686_5_gram498_left_eq : splitChild? row27686Orientation.signs box27686_5_gram498_run0 0 0 1 7 (-39866347068119) false = box27686_5_gram498_left := by decide +kernel

private def box27686_5_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram498_run0 0 0 1 7 (-39866347068119) true).map Grid.toRows)
private def box27686_5_gram498_right : Option (Grid 12) := box27686_5_gram498_rightRows.map Grid.ofRows
private theorem box27686_5_gram498_right_eq : splitChild? row27686Orientation.signs box27686_5_gram498_run0 0 0 1 7 (-39866347068119) true = box27686_5_gram498_right := by decide +kernel

private def box27686_5_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram498_left.bind (run row27686Orientation.signs 14 0xa871874184908174408184718490983084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_5_gram499_run0 : Option (Grid 12) := box27686_5_gram499_run0Rows.map Grid.ofRows
private theorem box27686_5_gram499_run0_eq : (box27686_5_gram498_left.bind (run row27686Orientation.signs 14 0xa871874184908174408184718490983084a78493807387a1a4717031)) = box27686_5_gram499_run0 := by decide +kernel

private theorem box27686_5_gram499_run : box27686_5_gram498_left.bind (run row27686Orientation.signs 14 0xa871874184908174408184718490983084a78493807387a1a4717031) = box27686_5_gram499_run0 :=
  box27686_5_gram499_run0_eq

def box27686_5_gram499 : Tree 12 := .close 14 0xa871874184908174408184718490983084a78493807387a1a4717031
private theorem box27686_5_gram499_checked : box27686_5_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram499_run (by decide +kernel)

private def box27686_5_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram498_right.bind (run row27686Orientation.signs 4 0x3210217332102173))).map Grid.toRows)
private def box27686_5_gram500_run0 : Option (Grid 12) := box27686_5_gram500_run0Rows.map Grid.ofRows
private theorem box27686_5_gram500_run0_eq : (box27686_5_gram498_right.bind (run row27686Orientation.signs 4 0x3210217332102173)) = box27686_5_gram500_run0 := by decide +kernel

private theorem box27686_5_gram500_run : box27686_5_gram498_right.bind (run row27686Orientation.signs 4 0x3210217332102173) = box27686_5_gram500_run0 :=
  box27686_5_gram500_run0_eq

private def box27686_5_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram500_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram500_left : Option (Grid 12) := box27686_5_gram500_leftRows.map Grid.ofRows
private theorem box27686_5_gram500_left_eq : splitChild? row27686Orientation.signs box27686_5_gram500_run0 0 0 1 10 (39866347068118) false = box27686_5_gram500_left := by decide +kernel

private def box27686_5_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram500_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram500_right : Option (Grid 12) := box27686_5_gram500_rightRows.map Grid.ofRows
private theorem box27686_5_gram500_right_eq : splitChild? row27686Orientation.signs box27686_5_gram500_run0 0 0 1 10 (39866347068118) true = box27686_5_gram500_right := by decide +kernel

private def box27686_5_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram500_left.bind (run row27686Orientation.signs 8 0x7653637284a7765387a175a1a4716320))).map Grid.toRows)
private def box27686_5_gram501_run0 : Option (Grid 12) := box27686_5_gram501_run0Rows.map Grid.ofRows
private theorem box27686_5_gram501_run0_eq : (box27686_5_gram500_left.bind (run row27686Orientation.signs 8 0x7653637284a7765387a175a1a4716320)) = box27686_5_gram501_run0 := by decide +kernel

private theorem box27686_5_gram501_run : box27686_5_gram500_left.bind (run row27686Orientation.signs 8 0x7653637284a7765387a175a1a4716320) = box27686_5_gram501_run0 :=
  box27686_5_gram501_run0_eq

private def box27686_5_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram501_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram501_left : Option (Grid 12) := box27686_5_gram501_leftRows.map Grid.ofRows
private theorem box27686_5_gram501_left_eq : splitChild? row27686Orientation.signs box27686_5_gram501_run0 0 0 3 7 (71905870424373) false = box27686_5_gram501_left := by decide +kernel

private def box27686_5_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram501_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram501_right : Option (Grid 12) := box27686_5_gram501_rightRows.map Grid.ofRows
private theorem box27686_5_gram501_right_eq : splitChild? row27686Orientation.signs box27686_5_gram501_run0 0 0 3 7 (71905870424373) true = box27686_5_gram501_right := by decide +kernel

private def box27686_5_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram501_left.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b7816387b184867363727632321063b996b88490984086402130321064a58073a6536372703284a154a1a48140818490984021303210b183817380737653703287a184a1213063203210b3a8b783817321736072a3717031))).map Grid.toRows)
private def box27686_5_gram502_run0 : Option (Grid 12) := box27686_5_gram502_run0Rows.map Grid.ofRows
private theorem box27686_5_gram502_run0_eq : (box27686_5_gram501_left.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b7816387b184867363727632321063b996b88490984086402130321064a58073a6536372703284a154a1a48140818490984021303210b183817380737653703287a184a1213063203210b3a8b783817321736072a3717031)) = box27686_5_gram502_run0 := by decide +kernel

private def box27686_5_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram502_run0.bind (run row27686Orientation.signs 18 0x82b6b2768673827363727632b7816387b184867363727632321063b996b8849098408640))).map Grid.toRows)
private def box27686_5_gram502_run32 : Option (Grid 12) := box27686_5_gram502_run32Rows.map Grid.ofRows
private theorem box27686_5_gram502_run32_eq : (box27686_5_gram502_run0.bind (run row27686Orientation.signs 18 0x82b6b2768673827363727632b7816387b184867363727632321063b996b8849098408640)) = box27686_5_gram502_run32 := by decide +kernel

private theorem box27686_5_gram502_run : box27686_5_gram501_left.bind (run row27686Orientation.signs 50 0x82b6b2768673827363727632b7816387b184867363727632321063b996b88490984086402130321064a58073a6536372703284a154a1a48140818490984021303210b183817380737653703287a184a1213063203210b3a8b783817321736072a3717031) = box27686_5_gram502_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x82b6b2768673827363727632b7816387b184867363727632321063b996b88490984086402130321064a58073a6536372703284a154a1a48140818490984021303210b183817380737653703287a184a1213063203210b3a8b783817321736072a3717031 box27686_5_gram502_run0_eq (box27686_5_gram502_run32_eq)

def box27686_5_gram502 : Tree 12 := .close 50 0x82b6b2768673827363727632b7816387b184867363727632321063b996b88490984086402130321064a58073a6536372703284a154a1a48140818490984021303210b183817380737653703287a184a1213063203210b3a8b783817321736072a3717031
private theorem box27686_5_gram502_checked : box27686_5_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram501_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram502_run (by decide +kernel)

private def box27686_5_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram501_right.bind (run row27686Orientation.signs 24 0x765363728490213032104081849098302130321084a77653637287a121303210b3a881732173807376536372a3717031))).map Grid.toRows)
private def box27686_5_gram503_run0 : Option (Grid 12) := box27686_5_gram503_run0Rows.map Grid.ofRows
private theorem box27686_5_gram503_run0_eq : (box27686_5_gram501_right.bind (run row27686Orientation.signs 24 0x765363728490213032104081849098302130321084a77653637287a121303210b3a881732173807376536372a3717031)) = box27686_5_gram503_run0 := by decide +kernel

private theorem box27686_5_gram503_run : box27686_5_gram501_right.bind (run row27686Orientation.signs 24 0x765363728490213032104081849098302130321084a77653637287a121303210b3a881732173807376536372a3717031) = box27686_5_gram503_run0 :=
  box27686_5_gram503_run0_eq

private def box27686_5_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram503_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram503_left : Option (Grid 12) := box27686_5_gram503_leftRows.map Grid.ofRows
private theorem box27686_5_gram503_left_eq : splitChild? row27686Orientation.signs box27686_5_gram503_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram503_left := by decide +kernel

private def box27686_5_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram503_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram503_right : Option (Grid 12) := box27686_5_gram503_rightRows.map Grid.ofRows
private theorem box27686_5_gram503_right_eq : splitChild? row27686Orientation.signs box27686_5_gram503_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram503_right := by decide +kernel

private def box27686_5_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram503_left.bind (run row27686Orientation.signs 5 0x8731817487a184a1a471))).map Grid.toRows)
private def box27686_5_gram504_run0 : Option (Grid 12) := box27686_5_gram504_run0Rows.map Grid.ofRows
private theorem box27686_5_gram504_run0_eq : (box27686_5_gram503_left.bind (run row27686Orientation.signs 5 0x8731817487a184a1a471)) = box27686_5_gram504_run0 := by decide +kernel

private theorem box27686_5_gram504_run : box27686_5_gram503_left.bind (run row27686Orientation.signs 5 0x8731817487a184a1a471) = box27686_5_gram504_run0 :=
  box27686_5_gram504_run0_eq

def box27686_5_gram504 : Tree 12 := .close 5 0x8731817487a184a1a471
private theorem box27686_5_gram504_checked : box27686_5_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram504_run (by decide +kernel)

private def box27686_5_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram503_right.bind (run row27686Orientation.signs 32 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_5_gram505_run0 : Option (Grid 12) := box27686_5_gram505_run0Rows.map Grid.ofRows
private theorem box27686_5_gram505_run0_eq : (box27686_5_gram503_right.bind (run row27686Orientation.signs 32 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031)) = box27686_5_gram505_run0 := by decide +kernel

private def box27686_5_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram505_run0.bind (run row27686Orientation.signs 18 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073))).map Grid.toRows)
private def box27686_5_gram505_run32 : Option (Grid 12) := box27686_5_gram505_run32Rows.map Grid.ofRows
private theorem box27686_5_gram505_run32_eq : (box27686_5_gram505_run0.bind (run row27686Orientation.signs 18 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073)) = box27686_5_gram505_run32 := by decide +kernel

private theorem box27686_5_gram505_run : box27686_5_gram503_right.bind (run row27686Orientation.signs 50 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031) = box27686_5_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031 box27686_5_gram505_run0_eq (box27686_5_gram505_run32_eq)

def box27686_5_gram505 : Tree 12 := .close 50 0x82b68273b25387a15371754186403210b3a8ba87b586528664a585738273527381738073a6536372607287a184a1b7814081547186402130321064a5b184b783b183817321738073a6537653607287a175a184a18571a4715471a3715371407175417031
private theorem box27686_5_gram505_checked : box27686_5_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram503_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram505_run (by decide +kernel)

def box27686_5_gram503 : Tree 12 := .split 24 0x765363728490213032104081849098302130321084a77653637287a121303210b3a881732173807376536372a3717031 1 7 (-28078501083034) box27686_5_gram504 box27686_5_gram505
private theorem box27686_5_gram503_checked : box27686_5_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram503_run box27686_5_gram503_left_eq box27686_5_gram503_right_eq box27686_5_gram504_checked box27686_5_gram505_checked

def box27686_5_gram501 : Tree 12 := .split 8 0x7653637284a7765387a175a1a4716320 3 7 (71905870424373) box27686_5_gram502 box27686_5_gram503
private theorem box27686_5_gram501_checked : box27686_5_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram500_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram501_run box27686_5_gram501_left_eq box27686_5_gram501_right_eq box27686_5_gram502_checked box27686_5_gram503_checked

private def box27686_5_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram500_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_5_gram506_run0 : Option (Grid 12) := box27686_5_gram506_run0Rows.map Grid.ofRows
private theorem box27686_5_gram506_run0_eq : (box27686_5_gram500_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_5_gram506_run0 := by decide +kernel

private theorem box27686_5_gram506_run : box27686_5_gram500_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_5_gram506_run0 :=
  box27686_5_gram506_run0_eq

private def box27686_5_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram506_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram506_left : Option (Grid 12) := box27686_5_gram506_leftRows.map Grid.ofRows
private theorem box27686_5_gram506_left_eq : splitChild? row27686Orientation.signs box27686_5_gram506_run0 0 0 3 7 (71905870424373) false = box27686_5_gram506_left := by decide +kernel

private def box27686_5_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram506_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram506_right : Option (Grid 12) := box27686_5_gram506_rightRows.map Grid.ofRows
private theorem box27686_5_gram506_right_eq : splitChild? row27686Orientation.signs box27686_5_gram506_run0 0 0 3 7 (71905870424373) true = box27686_5_gram506_right := by decide +kernel

private def box27686_5_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram506_left.bind (run row27686Orientation.signs 11 0x7653213032108273637287a121303210978381732173))).map Grid.toRows)
private def box27686_5_gram507_run0 : Option (Grid 12) := box27686_5_gram507_run0Rows.map Grid.ofRows
private theorem box27686_5_gram507_run0_eq : (box27686_5_gram506_left.bind (run row27686Orientation.signs 11 0x7653213032108273637287a121303210978381732173)) = box27686_5_gram507_run0 := by decide +kernel

private theorem box27686_5_gram507_run : box27686_5_gram506_left.bind (run row27686Orientation.signs 11 0x7653213032108273637287a121303210978381732173) = box27686_5_gram507_run0 :=
  box27686_5_gram507_run0_eq

private def box27686_5_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram507_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram507_left : Option (Grid 12) := box27686_5_gram507_leftRows.map Grid.ofRows
private theorem box27686_5_gram507_left_eq : splitChild? row27686Orientation.signs box27686_5_gram507_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram507_left := by decide +kernel

private def box27686_5_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram507_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram507_right : Option (Grid 12) := box27686_5_gram507_rightRows.map Grid.ofRows
private theorem box27686_5_gram507_right_eq : splitChild? row27686Orientation.signs box27686_5_gram507_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram507_right := by decide +kernel

private def box27686_5_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram507_left.bind (run row27686Orientation.signs 27 0x98719741718491748493819397839183817387a184a19871437197319180981084a743a7917497838173807387a19871a471a3717031))).map Grid.toRows)
private def box27686_5_gram508_run0 : Option (Grid 12) := box27686_5_gram508_run0Rows.map Grid.ofRows
private theorem box27686_5_gram508_run0_eq : (box27686_5_gram507_left.bind (run row27686Orientation.signs 27 0x98719741718491748493819397839183817387a184a19871437197319180981084a743a7917497838173807387a19871a471a3717031)) = box27686_5_gram508_run0 := by decide +kernel

private theorem box27686_5_gram508_run : box27686_5_gram507_left.bind (run row27686Orientation.signs 27 0x98719741718491748493819397839183817387a184a19871437197319180981084a743a7917497838173807387a19871a471a3717031) = box27686_5_gram508_run0 :=
  box27686_5_gram508_run0_eq

def box27686_5_gram508 : Tree 12 := .close 27 0x98719741718491748493819397839183817387a184a19871437197319180981084a743a7917497838173807387a19871a471a3717031
private theorem box27686_5_gram508_checked : box27686_5_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram507_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram508_run (by decide +kernel)

private def box27686_5_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram507_right.bind (run row27686Orientation.signs 30 0x826586738273526363527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a37153717031))).map Grid.toRows)
private def box27686_5_gram509_run0 : Option (Grid 12) := box27686_5_gram509_run0Rows.map Grid.ofRows
private theorem box27686_5_gram509_run0_eq : (box27686_5_gram507_right.bind (run row27686Orientation.signs 30 0x826586738273526363527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a37153717031)) = box27686_5_gram509_run0 := by decide +kernel

private theorem box27686_5_gram509_run : box27686_5_gram507_right.bind (run row27686Orientation.signs 30 0x826586738273526363527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a37153717031) = box27686_5_gram509_run0 :=
  box27686_5_gram509_run0_eq

def box27686_5_gram509 : Tree 12 := .close 30 0x826586738273526363527632321063a886a5a68585735273a6538672635287a1857153712130632032105273817321737653607275a1a37153717031
private theorem box27686_5_gram509_checked : box27686_5_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram507_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram509_run (by decide +kernel)

def box27686_5_gram507 : Tree 12 := .split 11 0x7653213032108273637287a121303210978381732173 1 7 (-28078501083034) box27686_5_gram508 box27686_5_gram509
private theorem box27686_5_gram507_checked : box27686_5_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram507_run box27686_5_gram507_left_eq box27686_5_gram507_right_eq box27686_5_gram508_checked box27686_5_gram509_checked

private def box27686_5_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram506_right.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_5_gram510_run0 : Option (Grid 12) := box27686_5_gram510_run0Rows.map Grid.ofRows
private theorem box27686_5_gram510_run0_eq : (box27686_5_gram506_right.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_5_gram510_run0 := by decide +kernel

private theorem box27686_5_gram510_run : box27686_5_gram506_right.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_5_gram510_run0 :=
  box27686_5_gram510_run0_eq

private def box27686_5_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram510_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram510_left : Option (Grid 12) := box27686_5_gram510_leftRows.map Grid.ofRows
private theorem box27686_5_gram510_left_eq : splitChild? row27686Orientation.signs box27686_5_gram510_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram510_left := by decide +kernel

private def box27686_5_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram510_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram510_right : Option (Grid 12) := box27686_5_gram510_rightRows.map Grid.ofRows
private theorem box27686_5_gram510_right_eq : splitChild? row27686Orientation.signs box27686_5_gram510_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram510_right := by decide +kernel

private def box27686_5_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram510_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173))).map Grid.toRows)
private def box27686_5_gram511_run0 : Option (Grid 12) := box27686_5_gram511_run0Rows.map Grid.ofRows
private theorem box27686_5_gram511_run0_eq : (box27686_5_gram510_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173)) = box27686_5_gram511_run0 := by decide +kernel

private theorem box27686_5_gram511_run : box27686_5_gram510_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917491738173) = box27686_5_gram511_run0 :=
  box27686_5_gram511_run0_eq

def box27686_5_gram511 : Tree 12 := .close 14 0x9871974171949174819397839183817387a198719731917491738173
private theorem box27686_5_gram511_checked : box27686_5_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram511_run (by decide +kernel)

private def box27686_5_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram510_right.bind (run row27686Orientation.signs 29 0x60727653632032106072213032108273527376532130632032106072213032108173765387a18571537121306320321081732173607275a17031))).map Grid.toRows)
private def box27686_5_gram512_run0 : Option (Grid 12) := box27686_5_gram512_run0Rows.map Grid.ofRows
private theorem box27686_5_gram512_run0_eq : (box27686_5_gram510_right.bind (run row27686Orientation.signs 29 0x60727653632032106072213032108273527376532130632032106072213032108173765387a18571537121306320321081732173607275a17031)) = box27686_5_gram512_run0 := by decide +kernel

private theorem box27686_5_gram512_run : box27686_5_gram510_right.bind (run row27686Orientation.signs 29 0x60727653632032106072213032108273527376532130632032106072213032108173765387a18571537121306320321081732173607275a17031) = box27686_5_gram512_run0 :=
  box27686_5_gram512_run0_eq

private def box27686_5_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram512_run0 0 0 1 10 (51654193053203) false).map Grid.toRows)
private def box27686_5_gram512_left : Option (Grid 12) := box27686_5_gram512_leftRows.map Grid.ofRows
private theorem box27686_5_gram512_left_eq : splitChild? row27686Orientation.signs box27686_5_gram512_run0 0 0 1 10 (51654193053203) false = box27686_5_gram512_left := by decide +kernel

private def box27686_5_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram512_run0 0 0 1 10 (51654193053203) true).map Grid.toRows)
private def box27686_5_gram512_right : Option (Grid 12) := box27686_5_gram512_rightRows.map Grid.ofRows
private theorem box27686_5_gram512_right_eq : splitChild? row27686Orientation.signs box27686_5_gram512_run0 0 0 1 10 (51654193053203) true = box27686_5_gram512_right := by decide +kernel

private def box27686_5_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram512_left.bind (run row27686Orientation.signs 20 0x826586738573827352735263763287a1537163a886a5a6858573a653635285a175a152a1a3716320))).map Grid.toRows)
private def box27686_5_gram513_run0 : Option (Grid 12) := box27686_5_gram513_run0Rows.map Grid.ofRows
private theorem box27686_5_gram513_run0_eq : (box27686_5_gram512_left.bind (run row27686Orientation.signs 20 0x826586738573827352735263763287a1537163a886a5a6858573a653635285a175a152a1a3716320)) = box27686_5_gram513_run0 := by decide +kernel

private theorem box27686_5_gram513_run : box27686_5_gram512_left.bind (run row27686Orientation.signs 20 0x826586738573827352735263763287a1537163a886a5a6858573a653635285a175a152a1a3716320) = box27686_5_gram513_run0 :=
  box27686_5_gram513_run0_eq

def box27686_5_gram513 : Tree 12 := .close 20 0x826586738573827352735263763287a1537163a886a5a6858573a653635285a175a152a1a3716320
private theorem box27686_5_gram513_checked : box27686_5_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram513_run (by decide +kernel)

private def box27686_5_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram512_right.bind (run row27686Orientation.signs 22 0x528682658673827352736352763287a1537163a886a5a685857352738173a653867287a185a175a1a3716320))).map Grid.toRows)
private def box27686_5_gram514_run0 : Option (Grid 12) := box27686_5_gram514_run0Rows.map Grid.ofRows
private theorem box27686_5_gram514_run0_eq : (box27686_5_gram512_right.bind (run row27686Orientation.signs 22 0x528682658673827352736352763287a1537163a886a5a685857352738173a653867287a185a175a1a3716320)) = box27686_5_gram514_run0 := by decide +kernel

private theorem box27686_5_gram514_run : box27686_5_gram512_right.bind (run row27686Orientation.signs 22 0x528682658673827352736352763287a1537163a886a5a685857352738173a653867287a185a175a1a3716320) = box27686_5_gram514_run0 :=
  box27686_5_gram514_run0_eq

def box27686_5_gram514 : Tree 12 := .close 22 0x528682658673827352736352763287a1537163a886a5a685857352738173a653867287a185a175a1a3716320
private theorem box27686_5_gram514_checked : box27686_5_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram514_run (by decide +kernel)

def box27686_5_gram512 : Tree 12 := .split 29 0x60727653632032106072213032108273527376532130632032106072213032108173765387a18571537121306320321081732173607275a17031 1 10 (51654193053203) box27686_5_gram513 box27686_5_gram514
private theorem box27686_5_gram512_checked : box27686_5_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram512_run box27686_5_gram512_left_eq box27686_5_gram512_right_eq box27686_5_gram513_checked box27686_5_gram514_checked

def box27686_5_gram510 : Tree 12 := .split 4 0x9783983080737031 1 7 (-28078501083034) box27686_5_gram511 box27686_5_gram512
private theorem box27686_5_gram510_checked : box27686_5_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram510_run box27686_5_gram510_left_eq box27686_5_gram510_right_eq box27686_5_gram511_checked box27686_5_gram512_checked

def box27686_5_gram506 : Tree 12 := .split 1 0x75a1 3 7 (71905870424373) box27686_5_gram507 box27686_5_gram510
private theorem box27686_5_gram506_checked : box27686_5_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram506_run box27686_5_gram506_left_eq box27686_5_gram506_right_eq box27686_5_gram507_checked box27686_5_gram510_checked

def box27686_5_gram500 : Tree 12 := .split 4 0x3210217332102173 1 10 (39866347068118) box27686_5_gram501 box27686_5_gram506
private theorem box27686_5_gram500_checked : box27686_5_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram500_run box27686_5_gram500_left_eq box27686_5_gram500_right_eq box27686_5_gram501_checked box27686_5_gram506_checked

def box27686_5_gram498 : Tree 12 := .split 2 0x98308073 1 7 (-39866347068119) box27686_5_gram499 box27686_5_gram500
theorem box27686_5_gram498_checked : box27686_5_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram498_run box27686_5_gram498_left_eq box27686_5_gram498_right_eq box27686_5_gram499_checked box27686_5_gram500_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
