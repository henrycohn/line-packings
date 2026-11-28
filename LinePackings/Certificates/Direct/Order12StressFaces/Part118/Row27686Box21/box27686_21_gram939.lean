module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram938_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_21_gram939_run0 : Option (Grid 12) := box27686_21_gram939_run0Rows.map Grid.ofRows
private theorem box27686_21_gram939_run0_eq : (box27686_21_gram938_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_21_gram939_run0 := by decide +kernel

private theorem box27686_21_gram939_run : box27686_21_gram938_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_21_gram939_run0 :=
  box27686_21_gram939_run0_eq

private def box27686_21_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram939_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram939_left : Option (Grid 12) := box27686_21_gram939_leftRows.map Grid.ofRows
private theorem box27686_21_gram939_left_eq : splitChild? row27686Orientation.signs box27686_21_gram939_run0 0 0 3 7 (77331724767431) false = box27686_21_gram939_left := by decide +kernel

private def box27686_21_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram939_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram939_right : Option (Grid 12) := box27686_21_gram939_rightRows.map Grid.ofRows
private theorem box27686_21_gram939_right_eq : splitChild? row27686Orientation.signs box27686_21_gram939_run0 0 0 3 7 (77331724767431) true = box27686_21_gram939_right := by decide +kernel

private def box27686_21_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram939_left.bind (run row27686Orientation.signs 11 0x97839830807387a1213081737653637287a132707031))).map Grid.toRows)
private def box27686_21_gram940_run0 : Option (Grid 12) := box27686_21_gram940_run0Rows.map Grid.ofRows
private theorem box27686_21_gram940_run0_eq : (box27686_21_gram939_left.bind (run row27686Orientation.signs 11 0x97839830807387a1213081737653637287a132707031)) = box27686_21_gram940_run0 := by decide +kernel

private theorem box27686_21_gram940_run : box27686_21_gram939_left.bind (run row27686Orientation.signs 11 0x97839830807387a1213081737653637287a132707031) = box27686_21_gram940_run0 :=
  box27686_21_gram940_run0_eq

private def box27686_21_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram940_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram940_left : Option (Grid 12) := box27686_21_gram940_leftRows.map Grid.ofRows
private theorem box27686_21_gram940_left_eq : splitChild? row27686Orientation.signs box27686_21_gram940_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram940_left := by decide +kernel

private def box27686_21_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram940_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram940_right : Option (Grid 12) := box27686_21_gram940_rightRows.map Grid.ofRows
private theorem box27686_21_gram940_right_eq : splitChild? row27686Orientation.signs box27686_21_gram940_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram940_right := by decide +kernel

private def box27686_21_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram940_left.bind (run row27686Orientation.signs 24 0xa87187418490981071949174819397839183817387a184a1408190318490981084a7917491738173807387a1a4717031))).map Grid.toRows)
private def box27686_21_gram941_run0 : Option (Grid 12) := box27686_21_gram941_run0Rows.map Grid.ofRows
private theorem box27686_21_gram941_run0_eq : (box27686_21_gram940_left.bind (run row27686Orientation.signs 24 0xa87187418490981071949174819397839183817387a184a1408190318490981084a7917491738173807387a1a4717031)) = box27686_21_gram941_run0 := by decide +kernel

private theorem box27686_21_gram941_run : box27686_21_gram940_left.bind (run row27686Orientation.signs 24 0xa87187418490981071949174819397839183817387a184a1408190318490981084a7917491738173807387a1a4717031) = box27686_21_gram941_run0 :=
  box27686_21_gram941_run0_eq

def box27686_21_gram941 : Tree 12 := .close 24 0xa87187418490981071949174819397839183817387a184a1408190318490981084a7917491738173807387a1a4717031
private theorem box27686_21_gram941_checked : box27686_21_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram940_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram941_run (by decide +kernel)

private def box27686_21_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram940_right.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a5817321737653637287a184a1321084a7b783b1838173217380737653637287a1a671547153717541849021303210b3a881732173607287a175a1a4715471a37140717031))).map Grid.toRows)
private def box27686_21_gram942_run0 : Option (Grid 12) := box27686_21_gram942_run0Rows.map Grid.ofRows
private theorem box27686_21_gram942_run0_eq : (box27686_21_gram940_right.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a5817321737653637287a184a1321084a7b783b1838173217380737653637287a1a671547153717541849021303210b3a881732173607287a175a1a4715471a37140717031)) = box27686_21_gram942_run0 := by decide +kernel

private def box27686_21_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram942_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a581732173))).map Grid.toRows)
private def box27686_21_gram942_run32 : Option (Grid 12) := box27686_21_gram942_run32Rows.map Grid.ofRows
private theorem box27686_21_gram942_run32_eq : (box27686_21_gram942_run0.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a581732173)) = box27686_21_gram942_run32 := by decide +kernel

private def box27686_21_gram942_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram942_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a5))).map Grid.toRows)
private def box27686_21_gram942_run64 : Option (Grid 12) := box27686_21_gram942_run64Rows.map Grid.ofRows
private theorem box27686_21_gram942_run64_eq : (box27686_21_gram942_run32.bind (run row27686Orientation.signs 32 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a5)) = box27686_21_gram942_run64 := by decide +kernel

private def box27686_21_gram942_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram942_run64.bind (run row27686Orientation.signs 18 0x3287218782b6b285526382b6b586b2768673763263877632b78163706387763263877632))).map Grid.toRows)
private def box27686_21_gram942_run96 : Option (Grid 12) := box27686_21_gram942_run96Rows.map Grid.ofRows
private theorem box27686_21_gram942_run96_eq : (box27686_21_gram942_run64.bind (run row27686Orientation.signs 18 0x3287218782b6b285526382b6b586b2768673763263877632b78163706387763263877632)) = box27686_21_gram942_run96 := by decide +kernel

private theorem box27686_21_gram942_run : box27686_21_gram940_right.bind (run row27686Orientation.signs 114 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a5817321737653637287a184a1321084a7b783b1838173217380737653637287a1a671547153717541849021303210b3a881732173607287a175a1a4715471a37140717031) = box27686_21_gram942_run96 :=
  run_from_eq row27686Orientation.signs 32 82 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a5817321737653637287a184a1321084a7b783b1838173217380737653637287a1a671547153717541849021303210b3a881732173607287a175a1a4715471a37140717031 box27686_21_gram942_run0_eq (run_from_eq row27686Orientation.signs 32 50 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a581732173 box27686_21_gram942_run32_eq (run_from_eq row27686Orientation.signs 32 18 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a5 box27686_21_gram942_run64_eq (box27686_21_gram942_run96_eq)))

private def box27686_21_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram942_run96 0 0 1 10 (36381919437510) false).map Grid.toRows)
private def box27686_21_gram942_left : Option (Grid 12) := box27686_21_gram942_leftRows.map Grid.ofRows
private theorem box27686_21_gram942_left_eq : splitChild? row27686Orientation.signs box27686_21_gram942_run96 0 0 1 10 (36381919437510) false = box27686_21_gram942_left := by decide +kernel

private def box27686_21_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram942_run96 0 0 1 10 (36381919437510) true).map Grid.toRows)
private def box27686_21_gram942_right : Option (Grid 12) := box27686_21_gram942_rightRows.map Grid.ofRows
private theorem box27686_21_gram942_right_eq : splitChild? row27686Orientation.signs box27686_21_gram942_run96 0 0 1 10 (36381919437510) true = box27686_21_gram942_right := by decide +kernel

private def box27686_21_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram942_left.bind (run row27686Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27686_21_gram943_run0 : Option (Grid 12) := box27686_21_gram943_run0Rows.map Grid.ofRows
private theorem box27686_21_gram943_run0_eq : (box27686_21_gram942_left.bind (run row27686Orientation.signs 1 0x3120)) = box27686_21_gram943_run0 := by decide +kernel

private theorem box27686_21_gram943_run : box27686_21_gram942_left.bind (run row27686Orientation.signs 1 0x3120) = box27686_21_gram943_run0 :=
  box27686_21_gram943_run0_eq

def box27686_21_gram943 : Tree 12 := .close 1 0x3120
private theorem box27686_21_gram943_checked : box27686_21_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram943_run (by decide +kernel)

private def box27686_21_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram942_right.bind (run row27686Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27686_21_gram944_run0 : Option (Grid 12) := box27686_21_gram944_run0Rows.map Grid.ofRows
private theorem box27686_21_gram944_run0_eq : (box27686_21_gram942_right.bind (run row27686Orientation.signs 1 0x3120)) = box27686_21_gram944_run0 := by decide +kernel

private theorem box27686_21_gram944_run : box27686_21_gram942_right.bind (run row27686Orientation.signs 1 0x3120) = box27686_21_gram944_run0 :=
  box27686_21_gram944_run0_eq

def box27686_21_gram944 : Tree 12 := .close 1 0x3120
private theorem box27686_21_gram944_checked : box27686_21_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram944_run (by decide +kernel)

def box27686_21_gram942 : Tree 12 := .split 114 0x3287218782b6b285526382b6b586b2768673763263877632b781637063877632638776326370864063a8608764a5b184a653637276324081a6718640321063a8608764a561a561732173a6536372763284a14081a6718541849098408640321063a864a561a5617321738073a653637287a14081a6718490984086403210608764a561a585738273617321738073a653765363724081a67184909840321061a5817321737653637287a184a1321084a7b783b1838173217380737653637287a1a671547153717541849021303210b3a881732173607287a175a1a4715471a37140717031 1 10 (36381919437510) box27686_21_gram943 box27686_21_gram944
private theorem box27686_21_gram942_checked : box27686_21_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram940_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram942_run box27686_21_gram942_left_eq box27686_21_gram942_right_eq box27686_21_gram943_checked box27686_21_gram944_checked

def box27686_21_gram940 : Tree 12 := .split 11 0x97839830807387a1213081737653637287a132707031 1 7 (-36381919437511) box27686_21_gram941 box27686_21_gram942
private theorem box27686_21_gram940_checked : box27686_21_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram939_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram940_run box27686_21_gram940_left_eq box27686_21_gram940_right_eq box27686_21_gram941_checked box27686_21_gram942_checked

private def box27686_21_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram939_right.bind (run row27686Orientation.signs 11 0x918098308073637287a1327092737653637270313270))).map Grid.toRows)
private def box27686_21_gram945_run0 : Option (Grid 12) := box27686_21_gram945_run0Rows.map Grid.ofRows
private theorem box27686_21_gram945_run0_eq : (box27686_21_gram939_right.bind (run row27686Orientation.signs 11 0x918098308073637287a1327092737653637270313270)) = box27686_21_gram945_run0 := by decide +kernel

private theorem box27686_21_gram945_run : box27686_21_gram939_right.bind (run row27686Orientation.signs 11 0x918098308073637287a1327092737653637270313270) = box27686_21_gram945_run0 :=
  box27686_21_gram945_run0_eq

private def box27686_21_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram945_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram945_left : Option (Grid 12) := box27686_21_gram945_leftRows.map Grid.ofRows
private theorem box27686_21_gram945_left_eq : splitChild? row27686Orientation.signs box27686_21_gram945_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram945_left := by decide +kernel

private def box27686_21_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram945_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram945_right : Option (Grid 12) := box27686_21_gram945_rightRows.map Grid.ofRows
private theorem box27686_21_gram945_right_eq : splitChild? row27686Orientation.signs box27686_21_gram945_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram945_right := by decide +kernel

private def box27686_21_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram945_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917497838173))).map Grid.toRows)
private def box27686_21_gram946_run0 : Option (Grid 12) := box27686_21_gram946_run0Rows.map Grid.ofRows
private theorem box27686_21_gram946_run0_eq : (box27686_21_gram945_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917497838173)) = box27686_21_gram946_run0 := by decide +kernel

private theorem box27686_21_gram946_run : box27686_21_gram945_left.bind (run row27686Orientation.signs 14 0x9871974171949174819397839183817387a198719731917497838173) = box27686_21_gram946_run0 :=
  box27686_21_gram946_run0_eq

def box27686_21_gram946 : Tree 12 := .close 14 0x9871974171949174819397839183817387a198719731917497838173
private theorem box27686_21_gram946_checked : box27686_21_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram946_run (by decide +kernel)

private def box27686_21_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram945_right.bind (run row27686Orientation.signs 22 0x81737653637060878473765387a1849063703270b3a8817380737653607287a175a1a3715371407175417031))).map Grid.toRows)
private def box27686_21_gram947_run0 : Option (Grid 12) := box27686_21_gram947_run0Rows.map Grid.ofRows
private theorem box27686_21_gram947_run0_eq : (box27686_21_gram945_right.bind (run row27686Orientation.signs 22 0x81737653637060878473765387a1849063703270b3a8817380737653607287a175a1a3715371407175417031)) = box27686_21_gram947_run0 := by decide +kernel

private theorem box27686_21_gram947_run : box27686_21_gram945_right.bind (run row27686Orientation.signs 22 0x81737653637060878473765387a1849063703270b3a8817380737653607287a175a1a3715371407175417031) = box27686_21_gram947_run0 :=
  box27686_21_gram947_run0_eq

private def box27686_21_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram947_run0 0 0 1 10 (36381919437510) false).map Grid.toRows)
private def box27686_21_gram947_left : Option (Grid 12) := box27686_21_gram947_leftRows.map Grid.ofRows
private theorem box27686_21_gram947_left_eq : splitChild? row27686Orientation.signs box27686_21_gram947_run0 0 0 1 10 (36381919437510) false = box27686_21_gram947_left := by decide +kernel

private def box27686_21_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram947_run0 0 0 1 10 (36381919437510) true).map Grid.toRows)
private def box27686_21_gram947_right : Option (Grid 12) := box27686_21_gram947_rightRows.map Grid.ofRows
private theorem box27686_21_gram947_right_eq : splitChild? row27686Orientation.signs box27686_21_gram947_run0 0 0 1 10 (36381919437510) true = box27686_21_gram947_right := by decide +kernel

private def box27686_21_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram947_left.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653763287a184a140815371a451854175418490637098408640b3a86387608764a56375a983867381738073a653765387a175a184a154a1a471a3716371a4516370))).map Grid.toRows)
private def box27686_21_gram948_run0 : Option (Grid 12) := box27686_21_gram948_run0Rows.map Grid.ofRows
private theorem box27686_21_gram948_run0_eq : (box27686_21_gram947_left.bind (run row27686Orientation.signs 32 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653763287a184a140815371a451854175418490637098408640b3a86387608764a56375a983867381738073a653765387a175a184a154a1a471a3716371a4516370)) = box27686_21_gram948_run0 := by decide +kernel

private def box27686_21_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram948_run0.bind (run row27686Orientation.signs 27 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653))).map Grid.toRows)
private def box27686_21_gram948_run32 : Option (Grid 12) := box27686_21_gram948_run32Rows.map Grid.ofRows
private theorem box27686_21_gram948_run32_eq : (box27686_21_gram948_run0.bind (run row27686Orientation.signs 27 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653)) = box27686_21_gram948_run32 := by decide +kernel

private theorem box27686_21_gram948_run : box27686_21_gram947_left.bind (run row27686Orientation.signs 59 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653763287a184a140815371a451854175418490637098408640b3a86387608764a56375a983867381738073a653765387a175a184a154a1a471a3716371a4516370) = box27686_21_gram948_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653763287a184a140815371a451854175418490637098408640b3a86387608764a56375a983867381738073a653765387a175a184a154a1a471a3716371a4516370 box27686_21_gram948_run0_eq (box27686_21_gram948_run32_eq)

def box27686_21_gram948 : Tree 12 := .close 59 0x82b992b8b29898b682b6b2858273b253925387a195a198409640864096b86087b58664a5a9749574978391838573527381738073a653763287a184a140815371a451854175418490637098408640b3a86387608764a56375a983867381738073a653765387a175a184a154a1a471a3716371a4516370
private theorem box27686_21_gram948_checked : box27686_21_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram947_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram948_run (by decide +kernel)

private def box27686_21_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram947_right.bind (run row27686Orientation.signs 32 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1849063709840864063a8608764a5827352738173a65376534081a67185715471537163708640608764a5617561738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram949_run0 : Option (Grid 12) := box27686_21_gram949_run0Rows.map Grid.ofRows
private theorem box27686_21_gram949_run0_eq : (box27686_21_gram947_right.bind (run row27686Orientation.signs 32 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1849063709840864063a8608764a5827352738173a65376534081a67185715471537163708640608764a5617561738073a653765387a175a184a154a1a471a371)) = box27686_21_gram949_run0 := by decide +kernel

private def box27686_21_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram949_run0.bind (run row27686Orientation.signs 31 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1))).map Grid.toRows)
private def box27686_21_gram949_run32 : Option (Grid 12) := box27686_21_gram949_run32Rows.map Grid.ofRows
private theorem box27686_21_gram949_run32_eq : (box27686_21_gram949_run0.bind (run row27686Orientation.signs 31 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1)) = box27686_21_gram949_run32 := by decide +kernel

private theorem box27686_21_gram949_run : box27686_21_gram947_right.bind (run row27686Orientation.signs 63 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1849063709840864063a8608764a5827352738173a65376534081a67185715471537163708640608764a5617561738073a653765387a175a184a154a1a471a371) = box27686_21_gram949_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1849063709840864063a8608764a5827352738173a65376534081a67185715471537163708640608764a5617561738073a653765387a175a184a154a1a471a371 box27686_21_gram949_run0_eq (box27686_21_gram949_run32_eq)

def box27686_21_gram949 : Tree 12 := .close 63 0x108381a28072a27121303287218782b6b285b253864082b6b58664a5a653b25364906370864096b86487b58664a58573a653763286406387763287a185a1849063709840864063a8608764a5827352738173a65376534081a67185715471537163708640608764a5617561738073a653765387a175a184a154a1a471a371
private theorem box27686_21_gram949_checked : box27686_21_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram947_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram949_run (by decide +kernel)

def box27686_21_gram947 : Tree 12 := .split 22 0x81737653637060878473765387a1849063703270b3a8817380737653607287a175a1a3715371407175417031 1 10 (36381919437510) box27686_21_gram948 box27686_21_gram949
private theorem box27686_21_gram947_checked : box27686_21_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram945_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram947_run box27686_21_gram947_left_eq box27686_21_gram947_right_eq box27686_21_gram948_checked box27686_21_gram949_checked

def box27686_21_gram945 : Tree 12 := .split 11 0x918098308073637287a1327092737653637270313270 1 7 (-36381919437511) box27686_21_gram946 box27686_21_gram947
private theorem box27686_21_gram945_checked : box27686_21_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram939_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram945_run box27686_21_gram945_left_eq box27686_21_gram945_right_eq box27686_21_gram946_checked box27686_21_gram947_checked

def box27686_21_gram939 : Tree 12 := .split 1 0x75a1 3 7 (77331724767431) box27686_21_gram940 box27686_21_gram945
theorem box27686_21_gram939_checked : box27686_21_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram938_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram939_run box27686_21_gram939_left_eq box27686_21_gram939_right_eq box27686_21_gram940_checked box27686_21_gram945_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
