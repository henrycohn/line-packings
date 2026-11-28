module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1665_run : box27686_28_gram1664_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1664_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1664_left

private def box27686_28_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1664_left 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1665_left : Option (Grid 12) := box27686_28_gram1665_leftRows.map Grid.ofRows
private theorem box27686_28_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1664_left 0 0 1 7 (-39887057426491) false = box27686_28_gram1665_left := by decide +kernel

private def box27686_28_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1664_left 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1665_right : Option (Grid 12) := box27686_28_gram1665_rightRows.map Grid.ofRows
private theorem box27686_28_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1664_left 0 0 1 7 (-39887057426491) true = box27686_28_gram1665_right := by decide +kernel

private def box27686_28_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1665_left.bind (run row27686Orientation.signs 30 0x765363729840807387a184a08493819398408493807353414031984084a7914387a1547143714031327043a787a3a0738073a07275a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1666_run0 : Option (Grid 12) := box27686_28_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1666_run0_eq : (box27686_28_gram1665_left.bind (run row27686Orientation.signs 30 0x765363729840807387a184a08493819398408493807353414031984084a7914387a1547143714031327043a787a3a0738073a07275a1a471a3717031)) = box27686_28_gram1666_run0 := by decide +kernel

private theorem box27686_28_gram1666_run : box27686_28_gram1665_left.bind (run row27686Orientation.signs 30 0x765363729840807387a184a08493819398408493807353414031984084a7914387a1547143714031327043a787a3a0738073a07275a1a471a3717031) = box27686_28_gram1666_run0 :=
  box27686_28_gram1666_run0_eq

private def box27686_28_gram1666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1666_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1666_left : Option (Grid 12) := box27686_28_gram1666_leftRows.map Grid.ofRows
private theorem box27686_28_gram1666_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1666_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1666_left := by decide +kernel

private def box27686_28_gram1666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1666_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1666_right : Option (Grid 12) := box27686_28_gram1666_rightRows.map Grid.ofRows
private theorem box27686_28_gram1666_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1666_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1666_right := by decide +kernel

private def box27686_28_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1666_left.bind (run row27686Orientation.signs 32 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840617584717621a94061a5978385738273217380739753a6537653635287a184a1954185414031327084938193a9835273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1667_run0 : Option (Grid 12) := box27686_28_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1667_run0_eq : (box27686_28_gram1666_left.bind (run row27686Orientation.signs 32 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840617584717621a94061a5978385738273217380739753a6537653635287a184a1954185414031327084938193a9835273a07391436372a3715371437170313270)) = box27686_28_gram1667_run0 := by decide +kernel

private def box27686_28_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1667_run0.bind (run row27686Orientation.signs 23 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840))).map Grid.toRows)
private def box27686_28_gram1667_run32 : Option (Grid 12) := box27686_28_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1667_run32_eq : (box27686_28_gram1667_run0.bind (run row27686Orientation.signs 23 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840)) = box27686_28_gram1667_run32 := by decide +kernel

private theorem box27686_28_gram1667_run : box27686_28_gram1666_left.bind (run row27686Orientation.signs 55 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840617584717621a94061a5978385738273217380739753a6537653635287a184a1954185414031327084938193a9835273a07391436372a3715371437170313270) = box27686_28_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840617584717621a94061a5978385738273217380739753a6537653635287a184a1954185414031327084938193a9835273a07391436372a3715371437170313270 box27686_28_gram1667_run0_eq (box27686_28_gram1667_run32_eq)

def box27686_28_gram1667 : Tree 12 := .close 55 0x7641762164909680648086b960a996b898b664a5a685617596718621762186b996b8617560729671862176219840617584717621a94061a5978385738273217380739753a6537653635287a184a1954185414031327084938193a9835273a07391436372a3715371437170313270
private theorem box27686_28_gram1667_checked : box27686_28_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1666_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1667_run (by decide +kernel)

private def box27686_28_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1666_right.bind (run row27686Orientation.signs 11 0x63528193527321733270914363726371537143717031))).map Grid.toRows)
private def box27686_28_gram1668_run0 : Option (Grid 12) := box27686_28_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1668_run0_eq : (box27686_28_gram1666_right.bind (run row27686Orientation.signs 11 0x63528193527321733270914363726371537143717031)) = box27686_28_gram1668_run0 := by decide +kernel

private theorem box27686_28_gram1668_run : box27686_28_gram1666_right.bind (run row27686Orientation.signs 11 0x63528193527321733270914363726371537143717031) = box27686_28_gram1668_run0 :=
  box27686_28_gram1668_run0_eq

private def box27686_28_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1668_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1668_left : Option (Grid 12) := box27686_28_gram1668_leftRows.map Grid.ofRows
private theorem box27686_28_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1668_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1668_left := by decide +kernel

private def box27686_28_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1668_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1668_right : Option (Grid 12) := box27686_28_gram1668_rightRows.map Grid.ofRows
private theorem box27686_28_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1668_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1668_right := by decide +kernel

private def box27686_28_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1668_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8617587a1967186717621984061758493819397535371954153414031762161a5917497838073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1669_run0 : Option (Grid 12) := box27686_28_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1669_run0_eq : (box27686_28_gram1668_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8617587a1967186717621984061758493819397535371954153414031762161a5917497838073a653765387a175a184a154a1a471a371)) = box27686_28_gram1669_run0 := by decide +kernel

private theorem box27686_28_gram1669_run : box27686_28_gram1668_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b8617587a1967186717621984061758493819397535371954153414031762161a5917497838073a653765387a175a184a154a1a471a371) = box27686_28_gram1669_run0 :=
  box27686_28_gram1669_run0_eq

def box27686_28_gram1669 : Tree 12 := .close 32 0x70627681608186b996b8617587a1967186717621984061758493819397535371954153414031762161a5917497838073a653765387a175a184a154a1a471a371
private theorem box27686_28_gram1669_checked : box27686_28_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1668_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1669_run (by decide +kernel)

private def box27686_28_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1668_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617597838273975387a196718671957195417621984096b8617598a384938193978386739143635287a1537140317621a940984043a761a552738173a0738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1670_run0 : Option (Grid 12) := box27686_28_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1670_run0_eq : (box27686_28_gram1668_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617597838273975387a196718671957195417621984096b8617598a384938193978386739143635287a1537140317621a940984043a761a552738173a0738073a653765387a175a184a154a1a471a371)) = box27686_28_gram1670_run0 := by decide +kernel

private def box27686_28_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1670_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b69675617597838273975387a1967186719571))).map Grid.toRows)
private def box27686_28_gram1670_run32 : Option (Grid 12) := box27686_28_gram1670_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1670_run32_eq : (box27686_28_gram1670_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b69675617597838273975387a1967186719571)) = box27686_28_gram1670_run32 := by decide +kernel

private theorem box27686_28_gram1670_run : box27686_28_gram1668_right.bind (run row27686Orientation.signs 45 0x862186b996b898b69675617597838273975387a196718671957195417621984096b8617598a384938193978386739143635287a1537140317621a940984043a761a552738173a0738073a653765387a175a184a154a1a471a371) = box27686_28_gram1670_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b69675617597838273975387a196718671957195417621984096b8617598a384938193978386739143635287a1537140317621a940984043a761a552738173a0738073a653765387a175a184a154a1a471a371 box27686_28_gram1670_run0_eq (box27686_28_gram1670_run32_eq)

def box27686_28_gram1670 : Tree 12 := .close 45 0x862186b996b898b69675617597838273975387a196718671957195417621984096b8617598a384938193978386739143635287a1537140317621a940984043a761a552738173a0738073a653765387a175a184a154a1a471a371
private theorem box27686_28_gram1670_checked : box27686_28_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1668_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1670_run (by decide +kernel)

def box27686_28_gram1668 : Tree 12 := .split 11 0x63528193527321733270914363726371537143717031 1 10 (102052188505405) box27686_28_gram1669 box27686_28_gram1670
private theorem box27686_28_gram1668_checked : box27686_28_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1666_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1668_run box27686_28_gram1668_left_eq box27686_28_gram1668_right_eq box27686_28_gram1669_checked box27686_28_gram1670_checked

def box27686_28_gram1666 : Tree 12 := .split 30 0x765363729840807387a184a08493819398408493807353414031984084a7914387a1547143714031327043a787a3a0738073a07275a1a471a3717031 3 7 (73883828969325) box27686_28_gram1667 box27686_28_gram1668
private theorem box27686_28_gram1666_checked : box27686_28_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1665_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1666_run box27686_28_gram1666_left_eq box27686_28_gram1666_right_eq box27686_28_gram1667_checked box27686_28_gram1668_checked

private def box27686_28_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1665_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031))).map Grid.toRows)
private def box27686_28_gram1671_run0 : Option (Grid 12) := box27686_28_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1671_run0_eq : (box27686_28_gram1665_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031)) = box27686_28_gram1671_run0 := by decide +kernel

private theorem box27686_28_gram1671_run : box27686_28_gram1665_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031) = box27686_28_gram1671_run0 :=
  box27686_28_gram1671_run0_eq

private def box27686_28_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1671_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram1671_left : Option (Grid 12) := box27686_28_gram1671_leftRows.map Grid.ofRows
private theorem box27686_28_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1671_run0 0 0 3 7 (73883828969325) false = box27686_28_gram1671_left := by decide +kernel

private def box27686_28_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1671_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram1671_right : Option (Grid 12) := box27686_28_gram1671_rightRows.map Grid.ofRows
private theorem box27686_28_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1671_run0 0 0 3 7 (73883828969325) true = box27686_28_gram1671_right := by decide +kernel

private def box27686_28_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1671_left.bind (run row27686Orientation.signs 32 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031))).map Grid.toRows)
private def box27686_28_gram1672_run0 : Option (Grid 12) := box27686_28_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1672_run0_eq : (box27686_28_gram1671_left.bind (run row27686Orientation.signs 32 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031)) = box27686_28_gram1672_run0 := by decide +kernel

private def box27686_28_gram1672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1672_run0.bind (run row27686Orientation.signs 17 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a1))).map Grid.toRows)
private def box27686_28_gram1672_run32 : Option (Grid 12) := box27686_28_gram1672_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1672_run32_eq : (box27686_28_gram1672_run0.bind (run row27686Orientation.signs 17 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a1)) = box27686_28_gram1672_run32 := by decide +kernel

private theorem box27686_28_gram1672_run : box27686_28_gram1671_left.bind (run row27686Orientation.signs 49 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031) = box27686_28_gram1672_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 box27686_28_gram1672_run0_eq (box27686_28_gram1672_run32_eq)

private def box27686_28_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1672_run32 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1672_left : Option (Grid 12) := box27686_28_gram1672_leftRows.map Grid.ofRows
private theorem box27686_28_gram1672_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1672_run32 0 0 1 10 (102052188505405) false = box27686_28_gram1672_left := by decide +kernel

private def box27686_28_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1672_run32 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1672_right : Option (Grid 12) := box27686_28_gram1672_rightRows.map Grid.ofRows
private theorem box27686_28_gram1672_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1672_run32 0 0 1 10 (102052188505405) true = box27686_28_gram1672_right := by decide +kernel

private def box27686_28_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1672_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5617597838173807350739753914387a184a1a68186715371405195417621984043a761a5a685617581738073507387a185a175a184a154a18571a471a3717621))).map Grid.toRows)
private def box27686_28_gram1673_run0 : Option (Grid 12) := box27686_28_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1673_run0_eq : (box27686_28_gram1672_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5617597838173807350739753914387a184a1a68186715371405195417621984043a761a5a685617581738073507387a185a175a184a154a18571a471a3717621)) = box27686_28_gram1673_run0 := by decide +kernel

private def box27686_28_gram1673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1673_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5))).map Grid.toRows)
private def box27686_28_gram1673_run32 : Option (Grid 12) := box27686_28_gram1673_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1673_run32_eq : (box27686_28_gram1673_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5)) = box27686_28_gram1673_run32 := by decide +kernel

private theorem box27686_28_gram1673_run : box27686_28_gram1672_left.bind (run row27686Orientation.signs 64 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5617597838173807350739753914387a184a1a68186715371405195417621984043a761a5a685617581738073507387a185a175a184a154a18571a471a3717621) = box27686_28_gram1673_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5617597838173807350739753914387a184a1a68186715371405195417621984043a761a5a685617581738073507387a185a175a184a154a18571a471a3717621 box27686_28_gram1673_run0_eq (box27686_28_gram1673_run32_eq)

def box27686_28_gram1673 : Tree 12 := .close 64 0x826186b996b898b661a561758273817387a1a681967186717621984086b996b898b661a5617597838173807387a184a1a6819671867140517621984096b861a5617597838173807350739753914387a184a1a68186715371405195417621984043a761a5a685617581738073507387a185a175a184a154a18571a471a3717621
private theorem box27686_28_gram1673_checked : box27686_28_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1672_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1673_run (by decide +kernel)

private def box27686_28_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1672_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758173967186717621984096b861a561759783975387a184a1a681867153714051954176219840a675617581738073507387a175a184a154a1a471))).map Grid.toRows)
private def box27686_28_gram1674_run0 : Option (Grid 12) := box27686_28_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1674_run0_eq : (box27686_28_gram1672_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758173967186717621984096b861a561759783975387a184a1a681867153714051954176219840a675617581738073507387a175a184a154a1a471)) = box27686_28_gram1674_run0 := by decide +kernel

private def box27686_28_gram1674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1674_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8))).map Grid.toRows)
private def box27686_28_gram1674_run32 : Option (Grid 12) := box27686_28_gram1674_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1674_run32_eq : (box27686_28_gram1674_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8)) = box27686_28_gram1674_run32 := by decide +kernel

private theorem box27686_28_gram1674_run : box27686_28_gram1672_right.bind (run row27686Orientation.signs 37 0x70627681608186b996b898b6967561758173967186717621984096b861a561759783975387a184a1a681867153714051954176219840a675617581738073507387a175a184a154a1a471) = box27686_28_gram1674_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627681608186b996b898b6967561758173967186717621984096b861a561759783975387a184a1a681867153714051954176219840a675617581738073507387a175a184a154a1a471 box27686_28_gram1674_run0_eq (box27686_28_gram1674_run32_eq)

def box27686_28_gram1674 : Tree 12 := .close 37 0x70627681608186b996b898b6967561758173967186717621984096b861a561759783975387a184a1a681867153714051954176219840a675617581738073507387a175a184a154a1a471
private theorem box27686_28_gram1674_checked : box27686_28_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1672_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1674_run (by decide +kernel)

def box27686_28_gram1672 : Tree 12 := .split 49 0x6175817387a176216175817387a176216175817387a176216175817387a1817387a176216175817387a176216175817387a176216175817387a1762184a761a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 1 10 (102052188505405) box27686_28_gram1673 box27686_28_gram1674
private theorem box27686_28_gram1672_checked : box27686_28_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1671_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1672_run box27686_28_gram1672_left_eq box27686_28_gram1672_right_eq box27686_28_gram1673_checked box27686_28_gram1674_checked

private def box27686_28_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1671_right.bind (run row27686Orientation.signs 32 0x84a76175807387a176216175817387a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031))).map Grid.toRows)
private def box27686_28_gram1675_run0 : Option (Grid 12) := box27686_28_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1675_run0_eq : (box27686_28_gram1671_right.bind (run row27686Orientation.signs 32 0x84a76175807387a176216175817387a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031)) = box27686_28_gram1675_run0 := by decide +kernel

private def box27686_28_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1675_run0.bind (run row27686Orientation.signs 3 0x84a761758073))).map Grid.toRows)
private def box27686_28_gram1675_run32 : Option (Grid 12) := box27686_28_gram1675_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1675_run32_eq : (box27686_28_gram1675_run0.bind (run row27686Orientation.signs 3 0x84a761758073)) = box27686_28_gram1675_run32 := by decide +kernel

private theorem box27686_28_gram1675_run : box27686_28_gram1671_right.bind (run row27686Orientation.signs 35 0x84a76175807387a176216175817387a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031) = box27686_28_gram1675_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x84a76175807387a176216175817387a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 box27686_28_gram1675_run0_eq (box27686_28_gram1675_run32_eq)

private def box27686_28_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1675_run32 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1675_left : Option (Grid 12) := box27686_28_gram1675_leftRows.map Grid.ofRows
private theorem box27686_28_gram1675_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1675_run32 0 0 1 10 (102052188505405) false = box27686_28_gram1675_left := by decide +kernel

private def box27686_28_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1675_run32 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1675_right : Option (Grid 12) := box27686_28_gram1675_rightRows.map Grid.ofRows
private theorem box27686_28_gram1675_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1675_run32 0 0 1 10 (102052188505405) true = box27686_28_gram1675_right := by decide +kernel

private def box27686_28_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1675_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a561758173807387a1a681967186717621984096b86175978381739753867153714051954176219840a67561758073507387a175a184a154a1))).map Grid.toRows)
private def box27686_28_gram1676_run0 : Option (Grid 12) := box27686_28_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1676_run0_eq : (box27686_28_gram1675_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a561758173807387a1a681967186717621984096b86175978381739753867153714051954176219840a67561758073507387a175a184a154a1)) = box27686_28_gram1676_run0 := by decide +kernel

private def box27686_28_gram1676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1676_run0.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_28_gram1676_run32 : Option (Grid 12) := box27686_28_gram1676_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1676_run32_eq : (box27686_28_gram1676_run0.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_28_gram1676_run32 := by decide +kernel

private theorem box27686_28_gram1676_run : box27686_28_gram1675_left.bind (run row27686Orientation.signs 35 0x70627681608186b996b898b661a561758173807387a1a681967186717621984096b86175978381739753867153714051954176219840a67561758073507387a175a184a154a1) = box27686_28_gram1676_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x70627681608186b996b898b661a561758173807387a1a681967186717621984096b86175978381739753867153714051954176219840a67561758073507387a175a184a154a1 box27686_28_gram1676_run0_eq (box27686_28_gram1676_run32_eq)

def box27686_28_gram1676 : Tree 12 := .close 35 0x70627681608186b996b898b661a561758173807387a1a681967186717621984096b86175978381739753867153714051954176219840a67561758073507387a175a184a154a1
private theorem box27686_28_gram1676_checked : box27686_28_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1675_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1676_run (by decide +kernel)

private def box27686_28_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1675_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6967561759783817380739753914387a184a1967186715371405195417621984096b843a76175978381738073507387a175a184a154a18671a471a37176219830))).map Grid.toRows)
private def box27686_28_gram1677_run0 : Option (Grid 12) := box27686_28_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1677_run0_eq : (box27686_28_gram1675_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6967561759783817380739753914387a184a1967186715371405195417621984096b843a76175978381738073507387a175a184a154a18671a471a37176219830)) = box27686_28_gram1677_run0 := by decide +kernel

private def box27686_28_gram1677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1677_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6))).map Grid.toRows)
private def box27686_28_gram1677_run32 : Option (Grid 12) := box27686_28_gram1677_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1677_run32_eq : (box27686_28_gram1677_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6)) = box27686_28_gram1677_run32 := by decide +kernel

private theorem box27686_28_gram1677_run : box27686_28_gram1675_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6967561759783817380739753914387a184a1967186715371405195417621984096b843a76175978381738073507387a175a184a154a18671a471a37176219830) = box27686_28_gram1677_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6967561759783817380739753914387a184a1967186715371405195417621984096b843a76175978381738073507387a175a184a154a18671a471a37176219830 box27686_28_gram1677_run0_eq (box27686_28_gram1677_run32_eq)

def box27686_28_gram1677 : Tree 12 := .close 48 0x63b996b8b39898b69675978387a176818671637195417621984086b996b898b6967561759783817380739753914387a184a1967186715371405195417621984096b843a76175978381738073507387a175a184a154a18671a471a37176219830
private theorem box27686_28_gram1677_checked : box27686_28_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1675_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1677_run (by decide +kernel)

def box27686_28_gram1675 : Tree 12 := .split 35 0x84a76175807387a176216175817387a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 1 10 (102052188505405) box27686_28_gram1676 box27686_28_gram1677
private theorem box27686_28_gram1675_checked : box27686_28_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1671_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1675_run box27686_28_gram1675_left_eq box27686_28_gram1675_right_eq box27686_28_gram1676_checked box27686_28_gram1677_checked

def box27686_28_gram1671 : Tree 12 := .split 7 0x63725471327075a1a47176517031 3 7 (73883828969325) box27686_28_gram1672 box27686_28_gram1675
private theorem box27686_28_gram1671_checked : box27686_28_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1665_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1671_run box27686_28_gram1671_left_eq box27686_28_gram1671_right_eq box27686_28_gram1672_checked box27686_28_gram1675_checked

def box27686_28_gram1665 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram1666 box27686_28_gram1671
theorem box27686_28_gram1665_checked : box27686_28_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1664_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1665_run box27686_28_gram1665_left_eq box27686_28_gram1665_right_eq box27686_28_gram1666_checked box27686_28_gram1671_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
