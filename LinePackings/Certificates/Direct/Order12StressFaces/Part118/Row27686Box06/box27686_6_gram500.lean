module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram499_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_6_gram500_run0 : Option (Grid 12) := box27686_6_gram500_run0Rows.map Grid.ofRows
private theorem box27686_6_gram500_run0_eq : (box27686_6_gram499_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_6_gram500_run0 := by decide +kernel

private theorem box27686_6_gram500_run : box27686_6_gram499_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_6_gram500_run0 :=
  box27686_6_gram500_run0_eq

private def box27686_6_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram500_run0 0 0 1 7 (-40359845613659) false).map Grid.toRows)
private def box27686_6_gram500_left : Option (Grid 12) := box27686_6_gram500_leftRows.map Grid.ofRows
private theorem box27686_6_gram500_left_eq : splitChild? row27686Orientation.signs box27686_6_gram500_run0 0 0 1 7 (-40359845613659) false = box27686_6_gram500_left := by decide +kernel

private def box27686_6_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram500_run0 0 0 1 7 (-40359845613659) true).map Grid.toRows)
private def box27686_6_gram500_right : Option (Grid 12) := box27686_6_gram500_rightRows.map Grid.ofRows
private theorem box27686_6_gram500_right_eq : splitChild? row27686Orientation.signs box27686_6_gram500_run0 0 0 1 7 (-40359845613659) true = box27686_6_gram500_right := by decide +kernel

private def box27686_6_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram500_left.bind (run row27686Orientation.signs 15 0xa8718741849081744081847187418490983084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_6_gram501_run0 : Option (Grid 12) := box27686_6_gram501_run0Rows.map Grid.ofRows
private theorem box27686_6_gram501_run0_eq : (box27686_6_gram500_left.bind (run row27686Orientation.signs 15 0xa8718741849081744081847187418490983084a78493807387a1a4717031)) = box27686_6_gram501_run0 := by decide +kernel

private theorem box27686_6_gram501_run : box27686_6_gram500_left.bind (run row27686Orientation.signs 15 0xa8718741849081744081847187418490983084a78493807387a1a4717031) = box27686_6_gram501_run0 :=
  box27686_6_gram501_run0_eq

def box27686_6_gram501 : Tree 12 := .close 15 0xa8718741849081744081847187418490983084a78493807387a1a4717031
private theorem box27686_6_gram501_checked : box27686_6_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram501_run (by decide +kernel)

private def box27686_6_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram500_right.bind (run row27686Orientation.signs 6 0x321021303210217332102173))).map Grid.toRows)
private def box27686_6_gram502_run0 : Option (Grid 12) := box27686_6_gram502_run0Rows.map Grid.ofRows
private theorem box27686_6_gram502_run0_eq : (box27686_6_gram500_right.bind (run row27686Orientation.signs 6 0x321021303210217332102173)) = box27686_6_gram502_run0 := by decide +kernel

private theorem box27686_6_gram502_run : box27686_6_gram500_right.bind (run row27686Orientation.signs 6 0x321021303210217332102173) = box27686_6_gram502_run0 :=
  box27686_6_gram502_run0_eq

private def box27686_6_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram502_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram502_left : Option (Grid 12) := box27686_6_gram502_leftRows.map Grid.ofRows
private theorem box27686_6_gram502_left_eq : splitChild? row27686Orientation.signs box27686_6_gram502_run0 0 0 1 10 (40359845613659) false = box27686_6_gram502_left := by decide +kernel

private def box27686_6_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram502_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram502_right : Option (Grid 12) := box27686_6_gram502_rightRows.map Grid.ofRows
private theorem box27686_6_gram502_right_eq : splitChild? row27686Orientation.signs box27686_6_gram502_run0 0 0 1 10 (40359845613659) true = box27686_6_gram502_right := by decide +kernel

private def box27686_6_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram502_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471))).map Grid.toRows)
private def box27686_6_gram503_run0 : Option (Grid 12) := box27686_6_gram503_run0Rows.map Grid.ofRows
private theorem box27686_6_gram503_run0_eq : (box27686_6_gram502_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471)) = box27686_6_gram503_run0 := by decide +kernel

private theorem box27686_6_gram503_run : box27686_6_gram502_left.bind (run row27686Orientation.signs 4 0x7653637275a1a471) = box27686_6_gram503_run0 :=
  box27686_6_gram503_run0_eq

private def box27686_6_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram503_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram503_left : Option (Grid 12) := box27686_6_gram503_leftRows.map Grid.ofRows
private theorem box27686_6_gram503_left_eq : splitChild? row27686Orientation.signs box27686_6_gram503_run0 0 0 3 7 (72239506832321) false = box27686_6_gram503_left := by decide +kernel

private def box27686_6_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram503_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram503_right : Option (Grid 12) := box27686_6_gram503_rightRows.map Grid.ofRows
private theorem box27686_6_gram503_right_eq : splitChild? row27686Orientation.signs box27686_6_gram503_run0 0 0 3 7 (72239506832321) true = box27686_6_gram503_right := by decide +kernel

private def box27686_6_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram503_left.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a5827381738073a65376536372703287a184a154a1a4814081849098402130321084a7b783b183817380737653703287a1213063203210b3a8817321736072a3717031))).map Grid.toRows)
private def box27686_6_gram504_run0 : Option (Grid 12) := box27686_6_gram504_run0Rows.map Grid.ofRows
private theorem box27686_6_gram504_run0_eq : (box27686_6_gram503_left.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a5827381738073a65376536372703287a184a154a1a4814081849098402130321084a7b783b183817380737653703287a1213063203210b3a8817321736072a3717031)) = box27686_6_gram504_run0 := by decide +kernel

private def box27686_6_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram504_run0.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a58273))).map Grid.toRows)
private def box27686_6_gram504_run32 : Option (Grid 12) := box27686_6_gram504_run32Rows.map Grid.ofRows
private theorem box27686_6_gram504_run32_eq : (box27686_6_gram504_run0.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a58273)) = box27686_6_gram504_run32 := by decide +kernel

private def box27686_6_gram504_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram504_run32.bind (run row27686Orientation.signs 15 0x82b6b2768673827363727632b78132106387b18463727632849098408640))).map Grid.toRows)
private def box27686_6_gram504_run64 : Option (Grid 12) := box27686_6_gram504_run64Rows.map Grid.ofRows
private theorem box27686_6_gram504_run64_eq : (box27686_6_gram504_run32.bind (run row27686Orientation.signs 15 0x82b6b2768673827363727632b78132106387b18463727632849098408640)) = box27686_6_gram504_run64 := by decide +kernel

private theorem box27686_6_gram504_run : box27686_6_gram503_left.bind (run row27686Orientation.signs 79 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a5827381738073a65376536372703287a184a154a1a4814081849098402130321084a7b783b183817380737653703287a1213063203210b3a8817321736072a3717031) = box27686_6_gram504_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a5827381738073a65376536372703287a184a154a1a4814081849098402130321084a7b783b183817380737653703287a1213063203210b3a8817321736072a3717031 box27686_6_gram504_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a58273 box27686_6_gram504_run32_eq (box27686_6_gram504_run64_eq))

def box27686_6_gram504 : Tree 12 := .close 79 0x82b6b2768673827363727632b78132106387b184637276328490984086402130321063b996b88173807363727632703287a140816371645184909840864064a5a6536182637284a154a1a481408184909840864021303210618764a5827381738073a65376536372703287a184a154a1a4814081849098402130321084a7b783b183817380737653703287a1213063203210b3a8817321736072a3717031
private theorem box27686_6_gram504_checked : box27686_6_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram504_run (by decide +kernel)

private def box27686_6_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram503_right.bind (run row27686Orientation.signs 15 0x6372408184909830321084a7817380737653637287a12130321021737031))).map Grid.toRows)
private def box27686_6_gram505_run0 : Option (Grid 12) := box27686_6_gram505_run0Rows.map Grid.ofRows
private theorem box27686_6_gram505_run0_eq : (box27686_6_gram503_right.bind (run row27686Orientation.signs 15 0x6372408184909830321084a7817380737653637287a12130321021737031)) = box27686_6_gram505_run0 := by decide +kernel

private theorem box27686_6_gram505_run : box27686_6_gram503_right.bind (run row27686Orientation.signs 15 0x6372408184909830321084a7817380737653637287a12130321021737031) = box27686_6_gram505_run0 :=
  box27686_6_gram505_run0_eq

private def box27686_6_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram505_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram505_left : Option (Grid 12) := box27686_6_gram505_leftRows.map Grid.ofRows
private theorem box27686_6_gram505_left_eq : splitChild? row27686Orientation.signs box27686_6_gram505_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram505_left := by decide +kernel

private def box27686_6_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram505_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram505_right : Option (Grid 12) := box27686_6_gram505_rightRows.map Grid.ofRows
private theorem box27686_6_gram505_right_eq : splitChild? row27686Orientation.signs box27686_6_gram505_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram505_right := by decide +kernel

private def box27686_6_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram505_left.bind (run row27686Orientation.signs 10 0x87418490984081748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_6_gram506_run0 : Option (Grid 12) := box27686_6_gram506_run0Rows.map Grid.ofRows
private theorem box27686_6_gram506_run0_eq : (box27686_6_gram505_left.bind (run row27686Orientation.signs 10 0x87418490984081748173807387a184a1a4717031)) = box27686_6_gram506_run0 := by decide +kernel

private theorem box27686_6_gram506_run : box27686_6_gram505_left.bind (run row27686Orientation.signs 10 0x87418490984081748173807387a184a1a4717031) = box27686_6_gram506_run0 :=
  box27686_6_gram506_run0_eq

def box27686_6_gram506 : Tree 12 := .close 10 0x87418490984081748173807387a184a1a4717031
private theorem box27686_6_gram506_checked : box27686_6_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram506_run (by decide +kernel)

private def box27686_6_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram505_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b25353717541864021303210b3a8b586528664a58573827352738073a6536372607287a184a1408154718490864064a5817321738073a6537653607287a175a184a18571a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_6_gram507_run0 : Option (Grid 12) := box27686_6_gram507_run0Rows.map Grid.ofRows
private theorem box27686_6_gram507_run0_eq : (box27686_6_gram505_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b25353717541864021303210b3a8b586528664a58573827352738073a6536372607287a184a1408154718490864064a5817321738073a6537653607287a175a184a18571a4715471a3715371407175417031)) = box27686_6_gram507_run0 := by decide +kernel

private def box27686_6_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram507_run0.bind (run row27686Orientation.signs 13 0x32103287218782b6b25353717541864021303210b3a8b5865286))).map Grid.toRows)
private def box27686_6_gram507_run32 : Option (Grid 12) := box27686_6_gram507_run32Rows.map Grid.ofRows
private theorem box27686_6_gram507_run32_eq : (box27686_6_gram507_run0.bind (run row27686Orientation.signs 13 0x32103287218782b6b25353717541864021303210b3a8b5865286)) = box27686_6_gram507_run32 := by decide +kernel

private theorem box27686_6_gram507_run : box27686_6_gram505_right.bind (run row27686Orientation.signs 45 0x32103287218782b6b25353717541864021303210b3a8b586528664a58573827352738073a6536372607287a184a1408154718490864064a5817321738073a6537653607287a175a184a18571a4715471a3715371407175417031) = box27686_6_gram507_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x32103287218782b6b25353717541864021303210b3a8b586528664a58573827352738073a6536372607287a184a1408154718490864064a5817321738073a6537653607287a175a184a18571a4715471a3715371407175417031 box27686_6_gram507_run0_eq (box27686_6_gram507_run32_eq)

def box27686_6_gram507 : Tree 12 := .close 45 0x32103287218782b6b25353717541864021303210b3a8b586528664a58573827352738073a6536372607287a184a1408154718490864064a5817321738073a6537653607287a175a184a18571a4715471a3715371407175417031
private theorem box27686_6_gram507_checked : box27686_6_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram507_run (by decide +kernel)

def box27686_6_gram505 : Tree 12 := .split 15 0x6372408184909830321084a7817380737653637287a12130321021737031 1 7 (-28594055385151) box27686_6_gram506 box27686_6_gram507
private theorem box27686_6_gram505_checked : box27686_6_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram505_run box27686_6_gram505_left_eq box27686_6_gram505_right_eq box27686_6_gram506_checked box27686_6_gram507_checked

def box27686_6_gram503 : Tree 12 := .split 4 0x7653637275a1a471 3 7 (72239506832321) box27686_6_gram504 box27686_6_gram505
private theorem box27686_6_gram503_checked : box27686_6_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram502_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram503_run box27686_6_gram503_left_eq box27686_6_gram503_right_eq box27686_6_gram504_checked box27686_6_gram505_checked

private def box27686_6_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram502_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_6_gram508_run0 : Option (Grid 12) := box27686_6_gram508_run0Rows.map Grid.ofRows
private theorem box27686_6_gram508_run0_eq : (box27686_6_gram502_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram508_run0 := by decide +kernel

private theorem box27686_6_gram508_run : box27686_6_gram502_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram508_run0 :=
  box27686_6_gram508_run0_eq

private def box27686_6_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram508_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram508_left : Option (Grid 12) := box27686_6_gram508_leftRows.map Grid.ofRows
private theorem box27686_6_gram508_left_eq : splitChild? row27686Orientation.signs box27686_6_gram508_run0 0 0 3 7 (72239506832321) false = box27686_6_gram508_left := by decide +kernel

private def box27686_6_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram508_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram508_right : Option (Grid 12) := box27686_6_gram508_rightRows.map Grid.ofRows
private theorem box27686_6_gram508_right_eq : splitChild? row27686Orientation.signs box27686_6_gram508_run0 0 0 3 7 (72239506832321) true = box27686_6_gram508_right := by decide +kernel

private def box27686_6_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram508_left.bind (run row27686Orientation.signs 11 0x87a19180213032102130321097838173217376536372))).map Grid.toRows)
private def box27686_6_gram509_run0 : Option (Grid 12) := box27686_6_gram509_run0Rows.map Grid.ofRows
private theorem box27686_6_gram509_run0_eq : (box27686_6_gram508_left.bind (run row27686Orientation.signs 11 0x87a19180213032102130321097838173217376536372)) = box27686_6_gram509_run0 := by decide +kernel

private theorem box27686_6_gram509_run : box27686_6_gram508_left.bind (run row27686Orientation.signs 11 0x87a19180213032102130321097838173217376536372) = box27686_6_gram509_run0 :=
  box27686_6_gram509_run0_eq

private def box27686_6_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram509_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram509_left : Option (Grid 12) := box27686_6_gram509_leftRows.map Grid.ofRows
private theorem box27686_6_gram509_left_eq : splitChild? row27686Orientation.signs box27686_6_gram509_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram509_left := by decide +kernel

private def box27686_6_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram509_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram509_right : Option (Grid 12) := box27686_6_gram509_rightRows.map Grid.ofRows
private theorem box27686_6_gram509_right_eq : splitChild? row27686Orientation.signs box27686_6_gram509_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram509_right := by decide +kernel

private def box27686_6_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram509_left.bind (run row27686Orientation.signs 17 0x9871974171949174819397839183987197319180917497838173807387a198717031))).map Grid.toRows)
private def box27686_6_gram510_run0 : Option (Grid 12) := box27686_6_gram510_run0Rows.map Grid.ofRows
private theorem box27686_6_gram510_run0_eq : (box27686_6_gram509_left.bind (run row27686Orientation.signs 17 0x9871974171949174819397839183987197319180917497838173807387a198717031)) = box27686_6_gram510_run0 := by decide +kernel

private theorem box27686_6_gram510_run : box27686_6_gram509_left.bind (run row27686Orientation.signs 17 0x9871974171949174819397839183987197319180917497838173807387a198717031) = box27686_6_gram510_run0 :=
  box27686_6_gram510_run0_eq

def box27686_6_gram510 : Tree 12 := .close 17 0x9871974171949174819397839183987197319180917497838173807387a198717031
private theorem box27686_6_gram510_checked : box27686_6_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram510_run (by decide +kernel)

private def box27686_6_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram509_right.bind (run row27686Orientation.signs 24 0x817661757632321063a886a5a6858573a653635287a185715371213063203210527381732173607275a1a37153717031))).map Grid.toRows)
private def box27686_6_gram511_run0 : Option (Grid 12) := box27686_6_gram511_run0Rows.map Grid.ofRows
private theorem box27686_6_gram511_run0_eq : (box27686_6_gram509_right.bind (run row27686Orientation.signs 24 0x817661757632321063a886a5a6858573a653635287a185715371213063203210527381732173607275a1a37153717031)) = box27686_6_gram511_run0 := by decide +kernel

private theorem box27686_6_gram511_run : box27686_6_gram509_right.bind (run row27686Orientation.signs 24 0x817661757632321063a886a5a6858573a653635287a185715371213063203210527381732173607275a1a37153717031) = box27686_6_gram511_run0 :=
  box27686_6_gram511_run0_eq

def box27686_6_gram511 : Tree 12 := .close 24 0x817661757632321063a886a5a6858573a653635287a185715371213063203210527381732173607275a1a37153717031
private theorem box27686_6_gram511_checked : box27686_6_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram511_run (by decide +kernel)

def box27686_6_gram509 : Tree 12 := .split 11 0x87a19180213032102130321097838173217376536372 1 7 (-28594055385151) box27686_6_gram510 box27686_6_gram511
private theorem box27686_6_gram509_checked : box27686_6_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram509_run box27686_6_gram509_left_eq box27686_6_gram509_right_eq box27686_6_gram510_checked box27686_6_gram511_checked

private def box27686_6_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram508_right.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_6_gram512_run0 : Option (Grid 12) := box27686_6_gram512_run0Rows.map Grid.ofRows
private theorem box27686_6_gram512_run0_eq : (box27686_6_gram508_right.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_6_gram512_run0 := by decide +kernel

private theorem box27686_6_gram512_run : box27686_6_gram508_right.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_6_gram512_run0 :=
  box27686_6_gram512_run0_eq

private def box27686_6_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram512_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram512_left : Option (Grid 12) := box27686_6_gram512_leftRows.map Grid.ofRows
private theorem box27686_6_gram512_left_eq : splitChild? row27686Orientation.signs box27686_6_gram512_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram512_left := by decide +kernel

private def box27686_6_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram512_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram512_right : Option (Grid 12) := box27686_6_gram512_rightRows.map Grid.ofRows
private theorem box27686_6_gram512_right_eq : splitChild? row27686Orientation.signs box27686_6_gram512_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram512_right := by decide +kernel

private def box27686_6_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram512_left.bind (run row27686Orientation.signs 26 0xa871874184909810719491748193978391838173807387a184a140819871973190318490918084a791748173807387a1a4717031))).map Grid.toRows)
private def box27686_6_gram513_run0 : Option (Grid 12) := box27686_6_gram513_run0Rows.map Grid.ofRows
private theorem box27686_6_gram513_run0_eq : (box27686_6_gram512_left.bind (run row27686Orientation.signs 26 0xa871874184909810719491748193978391838173807387a184a140819871973190318490918084a791748173807387a1a4717031)) = box27686_6_gram513_run0 := by decide +kernel

private theorem box27686_6_gram513_run : box27686_6_gram512_left.bind (run row27686Orientation.signs 26 0xa871874184909810719491748193978391838173807387a184a140819871973190318490918084a791748173807387a1a4717031) = box27686_6_gram513_run0 :=
  box27686_6_gram513_run0_eq

def box27686_6_gram513 : Tree 12 := .close 26 0xa871874184909810719491748193978391838173807387a184a140819871973190318490918084a791748173807387a1a4717031
private theorem box27686_6_gram513_checked : box27686_6_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram513_run (by decide +kernel)

private def box27686_6_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram512_right.bind (run row27686Orientation.signs 19 0x6072321081737653637287a18571213032107653537121306320321081732173607275a17031))).map Grid.toRows)
private def box27686_6_gram514_run0 : Option (Grid 12) := box27686_6_gram514_run0Rows.map Grid.ofRows
private theorem box27686_6_gram514_run0_eq : (box27686_6_gram512_right.bind (run row27686Orientation.signs 19 0x6072321081737653637287a18571213032107653537121306320321081732173607275a17031)) = box27686_6_gram514_run0 := by decide +kernel

private theorem box27686_6_gram514_run : box27686_6_gram512_right.bind (run row27686Orientation.signs 19 0x6072321081737653637287a18571213032107653537121306320321081732173607275a17031) = box27686_6_gram514_run0 :=
  box27686_6_gram514_run0_eq

private def box27686_6_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram514_run0 0 0 1 10 (52125635842167) false).map Grid.toRows)
private def box27686_6_gram514_left : Option (Grid 12) := box27686_6_gram514_leftRows.map Grid.ofRows
private theorem box27686_6_gram514_left_eq : splitChild? row27686Orientation.signs box27686_6_gram514_run0 0 0 1 10 (52125635842167) false = box27686_6_gram514_left := by decide +kernel

private def box27686_6_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram514_run0 0 0 1 10 (52125635842167) true).map Grid.toRows)
private def box27686_6_gram514_right : Option (Grid 12) := box27686_6_gram514_rightRows.map Grid.ofRows
private theorem box27686_6_gram514_right_eq : splitChild? row27686Orientation.signs box27686_6_gram514_run0 0 0 1 10 (52125635842167) true = box27686_6_gram514_right := by decide +kernel

private def box27686_6_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram514_left.bind (run row27686Orientation.signs 30 0x76326371765176213210638761872187617582658673527381736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320))).map Grid.toRows)
private def box27686_6_gram515_run0 : Option (Grid 12) := box27686_6_gram515_run0Rows.map Grid.ofRows
private theorem box27686_6_gram515_run0_eq : (box27686_6_gram514_left.bind (run row27686Orientation.signs 30 0x76326371765176213210638761872187617582658673527381736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320)) = box27686_6_gram515_run0 := by decide +kernel

private theorem box27686_6_gram515_run : box27686_6_gram514_left.bind (run row27686Orientation.signs 30 0x76326371765176213210638761872187617582658673527381736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320) = box27686_6_gram515_run0 :=
  box27686_6_gram515_run0_eq

def box27686_6_gram515 : Tree 12 := .close 30 0x76326371765176213210638761872187617582658673527381736352763287a185a1537163a886a5a685857352738173a65387a185a175a1a3716320
private theorem box27686_6_gram515_checked : box27686_6_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram514_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram515_run (by decide +kernel)

private def box27686_6_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram514_right.bind (run row27686Orientation.signs 14 0x85628652528686a5826585738273a6536352527387a185a175a1a371))).map Grid.toRows)
private def box27686_6_gram516_run0 : Option (Grid 12) := box27686_6_gram516_run0Rows.map Grid.ofRows
private theorem box27686_6_gram516_run0_eq : (box27686_6_gram514_right.bind (run row27686Orientation.signs 14 0x85628652528686a5826585738273a6536352527387a185a175a1a371)) = box27686_6_gram516_run0 := by decide +kernel

private theorem box27686_6_gram516_run : box27686_6_gram514_right.bind (run row27686Orientation.signs 14 0x85628652528686a5826585738273a6536352527387a185a175a1a371) = box27686_6_gram516_run0 :=
  box27686_6_gram516_run0_eq

def box27686_6_gram516 : Tree 12 := .close 14 0x85628652528686a5826585738273a6536352527387a185a175a1a371
private theorem box27686_6_gram516_checked : box27686_6_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram514_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram516_run (by decide +kernel)

def box27686_6_gram514 : Tree 12 := .split 19 0x6072321081737653637287a18571213032107653537121306320321081732173607275a17031 1 10 (52125635842167) box27686_6_gram515 box27686_6_gram516
private theorem box27686_6_gram514_checked : box27686_6_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram512_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram514_run box27686_6_gram514_left_eq box27686_6_gram514_right_eq box27686_6_gram515_checked box27686_6_gram516_checked

def box27686_6_gram512 : Tree 12 := .split 4 0x9783983080737031 1 7 (-28594055385151) box27686_6_gram513 box27686_6_gram514
private theorem box27686_6_gram512_checked : box27686_6_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram512_run box27686_6_gram512_left_eq box27686_6_gram512_right_eq box27686_6_gram513_checked box27686_6_gram514_checked

def box27686_6_gram508 : Tree 12 := .split 1 0x75a1 3 7 (72239506832321) box27686_6_gram509 box27686_6_gram512
private theorem box27686_6_gram508_checked : box27686_6_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram502_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram508_run box27686_6_gram508_left_eq box27686_6_gram508_right_eq box27686_6_gram509_checked box27686_6_gram512_checked

def box27686_6_gram502 : Tree 12 := .split 6 0x321021303210217332102173 1 10 (40359845613659) box27686_6_gram503 box27686_6_gram508
private theorem box27686_6_gram502_checked : box27686_6_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram500_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram502_run box27686_6_gram502_left_eq box27686_6_gram502_right_eq box27686_6_gram503_checked box27686_6_gram508_checked

def box27686_6_gram500 : Tree 12 := .split 2 0x98308073 1 7 (-40359845613659) box27686_6_gram501 box27686_6_gram502
theorem box27686_6_gram500_checked : box27686_6_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram499_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram500_run box27686_6_gram500_left_eq box27686_6_gram500_right_eq box27686_6_gram501_checked box27686_6_gram502_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
