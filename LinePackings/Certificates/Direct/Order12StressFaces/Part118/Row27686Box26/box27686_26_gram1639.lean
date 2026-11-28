module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1625_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210a273217380735073a37132717031))).map Grid.toRows)
private def box27686_26_gram1639_run0 : Option (Grid 12) := box27686_26_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1639_run0_eq : (box27686_26_gram1625_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210a273217380735073a37132717031)) = box27686_26_gram1639_run0 := by decide +kernel

private theorem box27686_26_gram1639_run : box27686_26_gram1625_right.bind (run row27686Orientation.signs 13 0x213032102130321021303210a273217380735073a37132717031) = box27686_26_gram1639_run0 :=
  box27686_26_gram1639_run0_eq

private def box27686_26_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1639_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram1639_left : Option (Grid 12) := box27686_26_gram1639_leftRows.map Grid.ofRows
private theorem box27686_26_gram1639_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1639_run0 0 0 1 10 (106910469005980) false = box27686_26_gram1639_left := by decide +kernel

private def box27686_26_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1639_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram1639_right : Option (Grid 12) := box27686_26_gram1639_rightRows.map Grid.ofRows
private theorem box27686_26_gram1639_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1639_run0 0 0 1 10 (106910469005980) true = box27686_26_gram1639_right := by decide +kernel

private def box27686_26_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1639_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051))).map Grid.toRows)
private def box27686_26_gram1640_run0 : Option (Grid 12) := box27686_26_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1640_run0_eq : (box27686_26_gram1639_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051)) = box27686_26_gram1640_run0 := by decide +kernel

private theorem box27686_26_gram1640_run : box27686_26_gram1639_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051) = box27686_26_gram1640_run0 :=
  box27686_26_gram1640_run0_eq

private def box27686_26_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1640_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram1640_left : Option (Grid 12) := box27686_26_gram1640_leftRows.map Grid.ofRows
private theorem box27686_26_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1640_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram1640_left := by decide +kernel

private def box27686_26_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1640_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram1640_right : Option (Grid 12) := box27686_26_gram1640_rightRows.map Grid.ofRows
private theorem box27686_26_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1640_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram1640_right := by decide +kernel

private def box27686_26_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1640_left.bind (run row27686Orientation.signs 32 0x80a48094a0844081903184a08490a480984084a7917484939783918390838173a0738073914387a143514031984084a787a38493807387a282a1a4715471a3714371a271827187317031))).map Grid.toRows)
private def box27686_26_gram1641_run0 : Option (Grid 12) := box27686_26_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1641_run0_eq : (box27686_26_gram1640_left.bind (run row27686Orientation.signs 32 0x80a48094a0844081903184a08490a480984084a7917484939783918390838173a0738073914387a143514031984084a787a38493807387a282a1a4715471a3714371a271827187317031)) = box27686_26_gram1641_run0 := by decide +kernel

private def box27686_26_gram1641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1641_run0.bind (run row27686Orientation.signs 5 0x80a48094a08440819031))).map Grid.toRows)
private def box27686_26_gram1641_run32 : Option (Grid 12) := box27686_26_gram1641_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1641_run32_eq : (box27686_26_gram1641_run0.bind (run row27686Orientation.signs 5 0x80a48094a08440819031)) = box27686_26_gram1641_run32 := by decide +kernel

private theorem box27686_26_gram1641_run : box27686_26_gram1640_left.bind (run row27686Orientation.signs 37 0x80a48094a0844081903184a08490a480984084a7917484939783918390838173a0738073914387a143514031984084a787a38493807387a282a1a4715471a3714371a271827187317031) = box27686_26_gram1641_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x80a48094a0844081903184a08490a480984084a7917484939783918390838173a0738073914387a143514031984084a787a38493807387a282a1a4715471a3714371a271827187317031 box27686_26_gram1641_run0_eq (box27686_26_gram1641_run32_eq)

def box27686_26_gram1641 : Tree 12 := .close 37 0x80a48094a0844081903184a08490a480984084a7917484939783918390838173a0738073914387a143514031984084a787a38493807387a282a1a4715471a3714371a271827187317031
private theorem box27686_26_gram1641_checked : box27686_26_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1640_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1641_run (by decide +kernel)

private def box27686_26_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1640_right.bind (run row27686Orientation.signs 19 0xb39887a1327098407051403184a08490984084a78173a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1642_run0 : Option (Grid 12) := box27686_26_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1642_run0_eq : (box27686_26_gram1640_right.bind (run row27686Orientation.signs 19 0xb39887a1327098407051403184a08490984084a78173a073807387a175a1a471a37143717031)) = box27686_26_gram1642_run0 := by decide +kernel

private theorem box27686_26_gram1642_run : box27686_26_gram1640_right.bind (run row27686Orientation.signs 19 0xb39887a1327098407051403184a08490984084a78173a073807387a175a1a471a37143717031) = box27686_26_gram1642_run0 :=
  box27686_26_gram1642_run0_eq

private def box27686_26_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1642_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1642_left : Option (Grid 12) := box27686_26_gram1642_leftRows.map Grid.ofRows
private theorem box27686_26_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1642_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1642_left := by decide +kernel

private def box27686_26_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1642_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1642_right : Option (Grid 12) := box27686_26_gram1642_rightRows.map Grid.ofRows
private theorem box27686_26_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1642_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1642_right := by decide +kernel

private def box27686_26_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1642_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783b18391838173807387a152a1b7819731873198402130b3989174b793b1938193978352739173817387a184a032709840917497838173a0738073a37153717031))).map Grid.toRows)
private def box27686_26_gram1643_run0 : Option (Grid 12) := box27686_26_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1643_run0_eq : (box27686_26_gram1642_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783b18391838173807387a152a1b7819731873198402130b3989174b793b1938193978352739173817387a184a032709840917497838173a0738073a37153717031)) = box27686_26_gram1643_run0 := by decide +kernel

private def box27686_26_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1643_run0.bind (run row27686Orientation.signs 26 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783))).map Grid.toRows)
private def box27686_26_gram1643_run32 : Option (Grid 12) := box27686_26_gram1643_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1643_run32_eq : (box27686_26_gram1643_run0.bind (run row27686Orientation.signs 26 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783)) = box27686_26_gram1643_run32 := by decide +kernel

private theorem box27686_26_gram1643_run : box27686_26_gram1642_left.bind (run row27686Orientation.signs 58 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783b18391838173807387a152a1b7819731873198402130b3989174b793b1938193978352739173817387a184a032709840917497838173a0738073a37153717031) = box27686_26_gram1643_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783b18391838173807387a152a1b7819731873198402130b3989174b793b1938193978352739173817387a184a032709840917497838173a0738073a37153717031 box27686_26_gram1643_run0_eq (box27686_26_gram1643_run32_eq)

def box27686_26_gram1643 : Tree 12 := .close 58 0x52b6b265b562b28182a0b198b597b19791748193978382739173817387a1b781a0819571973187319840b198b197917481939783b18391838173807387a152a1b7819731873198402130b3989174b793b1938193978352739173817387a184a032709840917497838173a0738073a37153717031
private theorem box27686_26_gram1643_checked : box27686_26_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1642_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1643_run (by decide +kernel)

private def box27686_26_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1642_right.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a185a1957185419731543186217621984061a591748193978391738173807387a14081a62184a084902130321043a791748193978376536372615287a152a14081a271527121309174978390838173a073807376536372a371537132717031))).map Grid.toRows)
private def box27686_26_gram1644_run0 : Option (Grid 12) := box27686_26_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1644_run0_eq : (box27686_26_gram1642_right.bind (run row27686Orientation.signs 32 0x86b996b896758675978387a185a1957185419731543186217621984061a591748193978391738173807387a14081a62184a084902130321043a791748193978376536372615287a152a14081a271527121309174978390838173a073807376536372a371537132717031)) = box27686_26_gram1644_run0 := by decide +kernel

private def box27686_26_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1644_run0.bind (run row27686Orientation.signs 21 0x86b996b896758675978387a185a1957185419731543186217621984061a5917481939783917381738073))).map Grid.toRows)
private def box27686_26_gram1644_run32 : Option (Grid 12) := box27686_26_gram1644_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1644_run32_eq : (box27686_26_gram1644_run0.bind (run row27686Orientation.signs 21 0x86b996b896758675978387a185a1957185419731543186217621984061a5917481939783917381738073)) = box27686_26_gram1644_run32 := by decide +kernel

private theorem box27686_26_gram1644_run : box27686_26_gram1642_right.bind (run row27686Orientation.signs 53 0x86b996b896758675978387a185a1957185419731543186217621984061a591748193978391738173807387a14081a62184a084902130321043a791748193978376536372615287a152a14081a271527121309174978390838173a073807376536372a371537132717031) = box27686_26_gram1644_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b896758675978387a185a1957185419731543186217621984061a591748193978391738173807387a14081a62184a084902130321043a791748193978376536372615287a152a14081a271527121309174978390838173a073807376536372a371537132717031 box27686_26_gram1644_run0_eq (box27686_26_gram1644_run32_eq)

def box27686_26_gram1644 : Tree 12 := .close 53 0x86b996b896758675978387a185a1957185419731543186217621984061a591748193978391738173807387a14081a62184a084902130321043a791748193978376536372615287a152a14081a271527121309174978390838173a073807376536372a371537132717031
private theorem box27686_26_gram1644_checked : box27686_26_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1642_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1644_run (by decide +kernel)

def box27686_26_gram1642 : Tree 12 := .split 19 0xb39887a1327098407051403184a08490984084a78173a073807387a175a1a471a37143717031 3 7 (108545294314623) box27686_26_gram1643 box27686_26_gram1644
private theorem box27686_26_gram1642_checked : box27686_26_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1640_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1642_run box27686_26_gram1642_left_eq box27686_26_gram1642_right_eq box27686_26_gram1643_checked box27686_26_gram1644_checked

def box27686_26_gram1640 : Tree 12 := .split 7 0x87a282a182a0a073a371a271a051 1 7 (-61474421511911) box27686_26_gram1641 box27686_26_gram1642
private theorem box27686_26_gram1640_checked : box27686_26_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1639_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1640_run box27686_26_gram1640_left_eq box27686_26_gram1640_right_eq box27686_26_gram1641_checked box27686_26_gram1642_checked

private def box27686_26_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1639_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_26_gram1645_run0 : Option (Grid 12) := box27686_26_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1645_run0_eq : (box27686_26_gram1639_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_26_gram1645_run0 := by decide +kernel

private theorem box27686_26_gram1645_run : box27686_26_gram1639_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_26_gram1645_run0 :=
  box27686_26_gram1645_run0_eq

private def box27686_26_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1645_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram1645_left : Option (Grid 12) := box27686_26_gram1645_leftRows.map Grid.ofRows
private theorem box27686_26_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1645_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram1645_left := by decide +kernel

private def box27686_26_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1645_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram1645_right : Option (Grid 12) := box27686_26_gram1645_rightRows.map Grid.ofRows
private theorem box27686_26_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1645_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram1645_right := by decide +kernel

private def box27686_26_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1645_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617597838621762198a087a082a0a980a9409540213032108073615287a195715471a27152714051543187a02130a0738073507376539143637275a1a4715471a3715371437132717651973175317031))).map Grid.toRows)
private def box27686_26_gram1646_run0 : Option (Grid 12) := box27686_26_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1646_run0_eq : (box27686_26_gram1645_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617597838621762198a087a082a0a980a9409540213032108073615287a195715471a27152714051543187a02130a0738073507376539143637275a1a4715471a3715371437132717651973175317031)) = box27686_26_gram1646_run0 := by decide +kernel

private def box27686_26_gram1646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1646_run0.bind (run row27686Orientation.signs 12 0x862186b996b89675617597838621762198a087a082a0a980))).map Grid.toRows)
private def box27686_26_gram1646_run32 : Option (Grid 12) := box27686_26_gram1646_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1646_run32_eq : (box27686_26_gram1646_run0.bind (run row27686Orientation.signs 12 0x862186b996b89675617597838621762198a087a082a0a980)) = box27686_26_gram1646_run32 := by decide +kernel

private theorem box27686_26_gram1646_run : box27686_26_gram1645_left.bind (run row27686Orientation.signs 44 0x862186b996b89675617597838621762198a087a082a0a980a9409540213032108073615287a195715471a27152714051543187a02130a0738073507376539143637275a1a4715471a3715371437132717651973175317031) = box27686_26_gram1646_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b89675617597838621762198a087a082a0a980a9409540213032108073615287a195715471a27152714051543187a02130a0738073507376539143637275a1a4715471a3715371437132717651973175317031 box27686_26_gram1646_run0_eq (box27686_26_gram1646_run32_eq)

def box27686_26_gram1646 : Tree 12 := .close 44 0x862186b996b89675617597838621762198a087a082a0a980a9409540213032108073615287a195715471a27152714051543187a02130a0738073507376539143637275a1a4715471a3715371437132717651973175317031
private theorem box27686_26_gram1646_checked : box27686_26_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1645_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1646_run (by decide +kernel)

private def box27686_26_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1645_right.bind (run row27686Orientation.signs 17 0x765398a03270a940637287a1547153717051403143a787a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram1647_run0 : Option (Grid 12) := box27686_26_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1647_run0_eq : (box27686_26_gram1645_right.bind (run row27686Orientation.signs 17 0x765398a03270a940637287a1547153717051403143a787a3a07375a1a471a3717031)) = box27686_26_gram1647_run0 := by decide +kernel

private theorem box27686_26_gram1647_run : box27686_26_gram1645_right.bind (run row27686Orientation.signs 17 0x765398a03270a940637287a1547153717051403143a787a3a07375a1a471a3717031) = box27686_26_gram1647_run0 :=
  box27686_26_gram1647_run0_eq

private def box27686_26_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1647_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram1647_left : Option (Grid 12) := box27686_26_gram1647_leftRows.map Grid.ofRows
private theorem box27686_26_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1647_run0 0 0 3 7 (108545294314623) false = box27686_26_gram1647_left := by decide +kernel

private def box27686_26_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1647_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram1647_right : Option (Grid 12) := box27686_26_gram1647_rightRows.map Grid.ofRows
private theorem box27686_26_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1647_run0 0 0 3 7 (108545294314623) true = box27686_26_gram1647_right := by decide +kernel

private def box27686_26_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1647_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617597838621762182a0984061a576a2a62184a061a5807387a1a62161a58193a621984061a5a621615252a1a27184a02130849352739543914395714031327043a797839143a37153717031))).map Grid.toRows)
private def box27686_26_gram1648_run0 : Option (Grid 12) := box27686_26_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1648_run0_eq : (box27686_26_gram1647_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617597838621762182a0984061a576a2a62184a061a5807387a1a62161a58193a621984061a5a621615252a1a27184a02130849352739543914395714031327043a797839143a37153717031)) = box27686_26_gram1648_run0 := by decide +kernel

private def box27686_26_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1648_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b89675617597838621762182a09840))).map Grid.toRows)
private def box27686_26_gram1648_run32 : Option (Grid 12) := box27686_26_gram1648_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1648_run32_eq : (box27686_26_gram1648_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b89675617597838621762182a09840)) = box27686_26_gram1648_run32 := by decide +kernel

private theorem box27686_26_gram1648_run : box27686_26_gram1647_left.bind (run row27686Orientation.signs 44 0x81628132826186b996b89675617597838621762182a0984061a576a2a62184a061a5807387a1a62161a58193a621984061a5a621615252a1a27184a02130849352739543914395714031327043a797839143a37153717031) = box27686_26_gram1648_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b89675617597838621762182a0984061a576a2a62184a061a5807387a1a62161a58193a621984061a5a621615252a1a27184a02130849352739543914395714031327043a797839143a37153717031 box27686_26_gram1648_run0_eq (box27686_26_gram1648_run32_eq)

def box27686_26_gram1648 : Tree 12 := .close 44 0x81628132826186b996b89675617597838621762182a0984061a576a2a62184a061a5807387a1a62161a58193a621984061a5a621615252a1a27184a02130849352739543914395714031327043a797839143a37153717031
private theorem box27686_26_gram1648_checked : box27686_26_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1647_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1648_run (by decide +kernel)

private def box27686_26_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1647_right.bind (run row27686Orientation.signs 32 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a09840213084938193527397537653984395439143904380436372615252a1a27195415431403184a03270213043a784935273a073807376536372a3715371327175317031))).map Grid.toRows)
private def box27686_26_gram1649_run0 : Option (Grid 12) := box27686_26_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1649_run0_eq : (box27686_26_gram1647_right.bind (run row27686Orientation.signs 32 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a09840213084938193527397537653984395439143904380436372615252a1a27195415431403184a03270213043a784935273a073807376536372a3715371327175317031)) = box27686_26_gram1649_run0 := by decide +kernel

private def box27686_26_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1649_run0.bind (run row27686Orientation.signs 21 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a098402130))).map Grid.toRows)
private def box27686_26_gram1649_run32 : Option (Grid 12) := box27686_26_gram1649_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1649_run32_eq : (box27686_26_gram1649_run0.bind (run row27686Orientation.signs 21 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a098402130)) = box27686_26_gram1649_run32 := by decide +kernel

private theorem box27686_26_gram1649_run : box27686_26_gram1647_right.bind (run row27686Orientation.signs 53 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a09840213084938193527397537653984395439143904380436372615252a1a27195415431403184a03270213043a784935273a073807376536372a3715371327175317031) = box27686_26_gram1649_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a09840213084938193527397537653984395439143904380436372615252a1a27195415431403184a03270213043a784935273a073807376536372a3715371327175317031 box27686_26_gram1649_run0_eq (box27686_26_gram1649_run32_eq)

def box27686_26_gram1649 : Tree 12 := .close 53 0x5182856281628261862182a086b996b896756175854380439571a27195418621762184a082a09840213084938193527397537653984395439143904380436372615252a1a27195415431403184a03270213043a784935273a073807376536372a3715371327175317031
private theorem box27686_26_gram1649_checked : box27686_26_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1647_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1649_run (by decide +kernel)

def box27686_26_gram1647 : Tree 12 := .split 17 0x765398a03270a940637287a1547153717051403143a787a3a07375a1a471a3717031 3 7 (108545294314623) box27686_26_gram1648 box27686_26_gram1649
private theorem box27686_26_gram1647_checked : box27686_26_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1645_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1647_run box27686_26_gram1647_left_eq box27686_26_gram1647_right_eq box27686_26_gram1648_checked box27686_26_gram1649_checked

def box27686_26_gram1645 : Tree 12 := .split 1 0xa051 1 7 (-61474421511911) box27686_26_gram1646 box27686_26_gram1647
private theorem box27686_26_gram1645_checked : box27686_26_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1639_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1645_run box27686_26_gram1645_left_eq box27686_26_gram1645_right_eq box27686_26_gram1646_checked box27686_26_gram1647_checked

def box27686_26_gram1639 : Tree 12 := .split 13 0x213032102130321021303210a273217380735073a37132717031 1 10 (106910469005980) box27686_26_gram1640 box27686_26_gram1645
theorem box27686_26_gram1639_checked : box27686_26_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1625_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1639_run box27686_26_gram1639_left_eq box27686_26_gram1639_right_eq box27686_26_gram1640_checked box27686_26_gram1645_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
