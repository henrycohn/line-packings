module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1793_run : box27686_29_gram1792_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1792_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1792_left

private def box27686_29_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1792_left 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1793_left : Option (Grid 12) := box27686_29_gram1793_leftRows.map Grid.ofRows
private theorem box27686_29_gram1793_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1792_left 0 0 1 7 (-40357871039510) false = box27686_29_gram1793_left := by decide +kernel

private def box27686_29_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1792_left 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1793_right : Option (Grid 12) := box27686_29_gram1793_rightRows.map Grid.ofRows
private theorem box27686_29_gram1793_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1792_left 0 0 1 7 (-40357871039510) true = box27686_29_gram1793_right := by decide +kernel

private def box27686_29_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1793_left.bind (run row27686Orientation.signs 29 0x765398408073637287a184a084938193807387a198408173807353414031914354714371327084a743a787a3a073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1794_run0 : Option (Grid 12) := box27686_29_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1794_run0_eq : (box27686_29_gram1793_left.bind (run row27686Orientation.signs 29 0x765398408073637287a184a084938193807387a198408173807353414031914354714371327084a743a787a3a073a07287a175a1a471a3717031)) = box27686_29_gram1794_run0 := by decide +kernel

private theorem box27686_29_gram1794_run : box27686_29_gram1793_left.bind (run row27686Orientation.signs 29 0x765398408073637287a184a084938193807387a198408173807353414031914354714371327084a743a787a3a073a07287a175a1a471a3717031) = box27686_29_gram1794_run0 :=
  box27686_29_gram1794_run0_eq

private def box27686_29_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1794_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1794_left : Option (Grid 12) := box27686_29_gram1794_leftRows.map Grid.ofRows
private theorem box27686_29_gram1794_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1794_run0 0 0 3 7 (74241901894555) false = box27686_29_gram1794_left := by decide +kernel

private def box27686_29_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1794_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1794_right : Option (Grid 12) := box27686_29_gram1794_rightRows.map Grid.ofRows
private theorem box27686_29_gram1794_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1794_run0 0 0 3 7 (74241901894555) true = box27686_29_gram1794_right := by decide +kernel

private def box27686_29_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1794_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b996b8617596718621762161757621984061758471762161a597838273217380739753a6537653635287a184a195414031327084938193527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram1795_run0 : Option (Grid 12) := box27686_29_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1795_run0_eq : (box27686_29_gram1794_left.bind (run row27686Orientation.signs 32 0x862186b996b898b66175967182618621762186b996b8617596718621762161757621984061758471762161a597838273217380739753a6537653635287a184a195414031327084938193527391436372a3715371437170313270)) = box27686_29_gram1795_run0 := by decide +kernel

private def box27686_29_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1795_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b66175967182618621762186b996b861759671))).map Grid.toRows)
private def box27686_29_gram1795_run32 : Option (Grid 12) := box27686_29_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1795_run32_eq : (box27686_29_gram1795_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b66175967182618621762186b996b861759671)) = box27686_29_gram1795_run32 := by decide +kernel

private theorem box27686_29_gram1795_run : box27686_29_gram1794_left.bind (run row27686Orientation.signs 45 0x862186b996b898b66175967182618621762186b996b8617596718621762161757621984061758471762161a597838273217380739753a6537653635287a184a195414031327084938193527391436372a3715371437170313270) = box27686_29_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b66175967182618621762186b996b8617596718621762161757621984061758471762161a597838273217380739753a6537653635287a184a195414031327084938193527391436372a3715371437170313270 box27686_29_gram1795_run0_eq (box27686_29_gram1795_run32_eq)

def box27686_29_gram1795 : Tree 12 := .close 45 0x862186b996b898b66175967182618621762186b996b8617596718621762161757621984061758471762161a597838273217380739753a6537653635287a184a195414031327084938193527391436372a3715371437170313270
private theorem box27686_29_gram1795_checked : box27686_29_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1794_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1795_run (by decide +kernel)

private def box27686_29_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1794_right.bind (run row27686Orientation.signs 11 0x63528193527321735341327091436372537143717031))).map Grid.toRows)
private def box27686_29_gram1796_run0 : Option (Grid 12) := box27686_29_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1796_run0_eq : (box27686_29_gram1794_right.bind (run row27686Orientation.signs 11 0x63528193527321735341327091436372537143717031)) = box27686_29_gram1796_run0 := by decide +kernel

private theorem box27686_29_gram1796_run : box27686_29_gram1794_right.bind (run row27686Orientation.signs 11 0x63528193527321735341327091436372537143717031) = box27686_29_gram1796_run0 :=
  box27686_29_gram1796_run0_eq

private def box27686_29_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1796_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1796_left : Option (Grid 12) := box27686_29_gram1796_leftRows.map Grid.ofRows
private theorem box27686_29_gram1796_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1796_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1796_left := by decide +kernel

private def box27686_29_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1796_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1796_right : Option (Grid 12) := box27686_29_gram1796_rightRows.map Grid.ofRows
private theorem box27686_29_gram1796_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1796_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1796_right := by decide +kernel

private def box27686_29_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1796_left.bind (run row27686Orientation.signs 32 0x409898b69675967186719541762186b996b8617584a1967186217621984061758493819397539143847153719541762143a761a5978382738073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1797_run0 : Option (Grid 12) := box27686_29_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1797_run0_eq : (box27686_29_gram1796_left.bind (run row27686Orientation.signs 32 0x409898b69675967186719541762186b996b8617584a1967186217621984061758493819397539143847153719541762143a761a5978382738073a653765387a175a184a154a1a471a371)) = box27686_29_gram1797_run0 := by decide +kernel

private def box27686_29_gram1797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1797_run0.bind (run row27686Orientation.signs 5 0x409898b6967596718671))).map Grid.toRows)
private def box27686_29_gram1797_run32 : Option (Grid 12) := box27686_29_gram1797_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1797_run32_eq : (box27686_29_gram1797_run0.bind (run row27686Orientation.signs 5 0x409898b6967596718671)) = box27686_29_gram1797_run32 := by decide +kernel

private theorem box27686_29_gram1797_run : box27686_29_gram1796_left.bind (run row27686Orientation.signs 37 0x409898b69675967186719541762186b996b8617584a1967186217621984061758493819397539143847153719541762143a761a5978382738073a653765387a175a184a154a1a471a371) = box27686_29_gram1797_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b69675967186719541762186b996b8617584a1967186217621984061758493819397539143847153719541762143a761a5978382738073a653765387a175a184a154a1a471a371 box27686_29_gram1797_run0_eq (box27686_29_gram1797_run32_eq)

def box27686_29_gram1797 : Tree 12 := .close 37 0x409898b69675967186719541762186b996b8617584a1967186217621984061758493819397539143847153719541762143a761a5978382738073a653765387a175a184a154a1a471a371
private theorem box27686_29_gram1797_checked : box27686_29_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1796_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1797_run (by decide +kernel)

private def box27686_29_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1796_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a397838073975387a19671954186217621a9406175819397838273914387a1537140317621984043a761a5a073a653765375a184a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1798_run0 : Option (Grid 12) := box27686_29_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1798_run0_eq : (box27686_29_gram1796_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617598a397838073975387a19671954186217621a9406175819397838273914387a1537140317621984043a761a5a073a653765375a184a154a1a471a371)) = box27686_29_gram1798_run0 := by decide +kernel

private def box27686_29_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1798_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8))).map Grid.toRows)
private def box27686_29_gram1798_run32 : Option (Grid 12) := box27686_29_gram1798_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1798_run32_eq : (box27686_29_gram1798_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8)) = box27686_29_gram1798_run32 := by decide +kernel

private theorem box27686_29_gram1798_run : box27686_29_gram1796_right.bind (run row27686Orientation.signs 37 0x70627681608186b996b89675617598a397838073975387a19671954186217621a9406175819397838273914387a1537140317621984043a761a5a073a653765375a184a154a1a471a371) = box27686_29_gram1798_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627681608186b996b89675617598a397838073975387a19671954186217621a9406175819397838273914387a1537140317621984043a761a5a073a653765375a184a154a1a471a371 box27686_29_gram1798_run0_eq (box27686_29_gram1798_run32_eq)

def box27686_29_gram1798 : Tree 12 := .close 37 0x70627681608186b996b89675617598a397838073975387a19671954186217621a9406175819397838273914387a1537140317621984043a761a5a073a653765375a184a154a1a471a371
private theorem box27686_29_gram1798_checked : box27686_29_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1796_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1798_run (by decide +kernel)

def box27686_29_gram1796 : Tree 12 := .split 11 0x63528193527321735341327091436372537143717031 1 10 (102453057852047) box27686_29_gram1797 box27686_29_gram1798
private theorem box27686_29_gram1796_checked : box27686_29_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1794_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1796_run box27686_29_gram1796_left_eq box27686_29_gram1796_right_eq box27686_29_gram1797_checked box27686_29_gram1798_checked

def box27686_29_gram1794 : Tree 12 := .split 29 0x765398408073637287a184a084938193807387a198408173807353414031914354714371327084a743a787a3a073a07287a175a1a471a3717031 3 7 (74241901894555) box27686_29_gram1795 box27686_29_gram1796
private theorem box27686_29_gram1794_checked : box27686_29_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1793_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1794_run box27686_29_gram1794_left_eq box27686_29_gram1794_right_eq box27686_29_gram1795_checked box27686_29_gram1796_checked

private def box27686_29_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1793_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031))).map Grid.toRows)
private def box27686_29_gram1799_run0 : Option (Grid 12) := box27686_29_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1799_run0_eq : (box27686_29_gram1793_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031)) = box27686_29_gram1799_run0 := by decide +kernel

private theorem box27686_29_gram1799_run : box27686_29_gram1793_right.bind (run row27686Orientation.signs 7 0x63725471327075a1a47176517031) = box27686_29_gram1799_run0 :=
  box27686_29_gram1799_run0_eq

private def box27686_29_gram1799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1799_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram1799_left : Option (Grid 12) := box27686_29_gram1799_leftRows.map Grid.ofRows
private theorem box27686_29_gram1799_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1799_run0 0 0 3 7 (74241901894555) false = box27686_29_gram1799_left := by decide +kernel

private def box27686_29_gram1799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1799_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram1799_right : Option (Grid 12) := box27686_29_gram1799_rightRows.map Grid.ofRows
private theorem box27686_29_gram1799_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1799_run0 0 0 3 7 (74241901894555) true = box27686_29_gram1799_right := by decide +kernel

private def box27686_29_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1799_left.bind (run row27686Orientation.signs 26 0x6175817387a1762184a76175817387a1762161a581732173a65376539143635287a14031327043a75273817387a1a37153717031))).map Grid.toRows)
private def box27686_29_gram1800_run0 : Option (Grid 12) := box27686_29_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1800_run0_eq : (box27686_29_gram1799_left.bind (run row27686Orientation.signs 26 0x6175817387a1762184a76175817387a1762161a581732173a65376539143635287a14031327043a75273817387a1a37153717031)) = box27686_29_gram1800_run0 := by decide +kernel

private theorem box27686_29_gram1800_run : box27686_29_gram1799_left.bind (run row27686Orientation.signs 26 0x6175817387a1762184a76175817387a1762161a581732173a65376539143635287a14031327043a75273817387a1a37153717031) = box27686_29_gram1800_run0 :=
  box27686_29_gram1800_run0_eq

private def box27686_29_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1800_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1800_left : Option (Grid 12) := box27686_29_gram1800_leftRows.map Grid.ofRows
private theorem box27686_29_gram1800_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1800_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1800_left := by decide +kernel

private def box27686_29_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1800_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1800_right : Option (Grid 12) := box27686_29_gram1800_rightRows.map Grid.ofRows
private theorem box27686_29_gram1800_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1800_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1800_right := by decide +kernel

private def box27686_29_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1800_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a56175978381738073975387a184a1a6818671405195417621984061a5a68561758573817380735073914387a185a153714051762143a761758173507387a175a184a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1801_run0 : Option (Grid 12) := box27686_29_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1801_run0_eq : (box27686_29_gram1800_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a56175978381738073975387a184a1a6818671405195417621984061a5a68561758573817380735073914387a185a153714051762143a761758173507387a175a184a154a1a471a3717621)) = box27686_29_gram1801_run0 := by decide +kernel

private def box27686_29_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1801_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a561759783817380739753))).map Grid.toRows)
private def box27686_29_gram1801_run32 : Option (Grid 12) := box27686_29_gram1801_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1801_run32_eq : (box27686_29_gram1801_run0.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a561759783817380739753)) = box27686_29_gram1801_run32 := by decide +kernel

private def box27686_29_gram1801_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1801_run32.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b661a56175a68196718671762186b9))).map Grid.toRows)
private def box27686_29_gram1801_run64 : Option (Grid 12) := box27686_29_gram1801_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1801_run64_eq : (box27686_29_gram1801_run32.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b661a56175a68196718671762186b9)) = box27686_29_gram1801_run64 := by decide +kernel

private theorem box27686_29_gram1801_run : box27686_29_gram1800_left.bind (run row27686Orientation.signs 77 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a56175978381738073975387a184a1a6818671405195417621984061a5a68561758573817380735073914387a185a153714051762143a761758173507387a175a184a154a1a471a3717621) = box27686_29_gram1801_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a56175978381738073975387a184a1a6818671405195417621984061a5a68561758573817380735073914387a185a153714051762143a761758173507387a175a184a154a1a471a3717621 box27686_29_gram1801_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a561759783817380739753 box27686_29_gram1801_run32_eq (box27686_29_gram1801_run64_eq))

def box27686_29_gram1801 : Tree 12 := .close 77 0x70627681608186b996b898b661a56175a68196718671762186b996b898b661a56175978387a1a681967186717621984096b898b661a5617597838173807387a184a1a681967186717621984096b861a56175978381738073975387a184a1a6818671405195417621984061a5a68561758573817380735073914387a185a153714051762143a761758173507387a175a184a154a1a471a3717621
private theorem box27686_29_gram1801_checked : box27686_29_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1800_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1801_run (by decide +kernel)

private def box27686_29_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1800_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a68196718671954150317621984096b8a685617585735273817380739753914387a185a184a186715371405195417621984043a76175a2738173a0738073507387a175a184a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1802_run0 : Option (Grid 12) := box27686_29_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1802_run0_eq : (box27686_29_gram1800_right.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a68196718671954150317621984096b8a685617585735273817380739753914387a185a184a186715371405195417621984043a76175a2738173a0738073507387a175a184a154a1a471a3717621)) = box27686_29_gram1802_run0 := by decide +kernel

private def box27686_29_gram1802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1802_run0.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a681967186719541503176219840))).map Grid.toRows)
private def box27686_29_gram1802_run32 : Option (Grid 12) := box27686_29_gram1802_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1802_run32_eq : (box27686_29_gram1802_run0.bind (run row27686Orientation.signs 32 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a681967186719541503176219840)) = box27686_29_gram1802_run32 := by decide +kernel

private def box27686_29_gram1802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1802_run32.bind (run row27686Orientation.signs 4 0x6490648086b960a9))).map Grid.toRows)
private def box27686_29_gram1802_run64 : Option (Grid 12) := box27686_29_gram1802_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1802_run64_eq : (box27686_29_gram1802_run32.bind (run row27686Orientation.signs 4 0x6490648086b960a9)) = box27686_29_gram1802_run64 := by decide +kernel

private theorem box27686_29_gram1802_run : box27686_29_gram1800_right.bind (run row27686Orientation.signs 68 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a68196718671954150317621984096b8a685617585735273817380739753914387a185a184a186715371405195417621984043a76175a2738173a0738073507387a175a184a154a1a471a3717621) = box27686_29_gram1802_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a68196718671954150317621984096b8a685617585735273817380739753914387a185a184a186715371405195417621984043a76175a2738173a0738073507387a175a184a154a1a471a3717621 box27686_29_gram1802_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a681967186719541503176219840 box27686_29_gram1802_run32_eq (box27686_29_gram1802_run64_eq))

def box27686_29_gram1802 : Tree 12 := .close 68 0x6490648086b960a996b898b664a59675a974978364a1a6818671a62176218490984086b996b898b661a596756175978380739753605287a184a1a68196718671954150317621984096b8a685617585735273817380739753914387a185a184a186715371405195417621984043a76175a2738173a0738073507387a175a184a154a1a471a3717621
private theorem box27686_29_gram1802_checked : box27686_29_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1800_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1802_run (by decide +kernel)

def box27686_29_gram1800 : Tree 12 := .split 26 0x6175817387a1762184a76175817387a1762161a581732173a65376539143635287a14031327043a75273817387a1a37153717031 1 10 (102453057852047) box27686_29_gram1801 box27686_29_gram1802
private theorem box27686_29_gram1800_checked : box27686_29_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1799_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1800_run box27686_29_gram1800_left_eq box27686_29_gram1800_right_eq box27686_29_gram1801_checked box27686_29_gram1802_checked

private def box27686_29_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1799_right.bind (run row27686Orientation.signs 30 0x84a7617587a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031))).map Grid.toRows)
private def box27686_29_gram1803_run0 : Option (Grid 12) := box27686_29_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1803_run0_eq : (box27686_29_gram1799_right.bind (run row27686Orientation.signs 30 0x84a7617587a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031)) = box27686_29_gram1803_run0 := by decide +kernel

private theorem box27686_29_gram1803_run : box27686_29_gram1799_right.bind (run row27686Orientation.signs 30 0x84a7617587a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031) = box27686_29_gram1803_run0 :=
  box27686_29_gram1803_run0_eq

private def box27686_29_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1803_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1803_left : Option (Grid 12) := box27686_29_gram1803_leftRows.map Grid.ofRows
private theorem box27686_29_gram1803_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1803_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1803_left := by decide +kernel

private def box27686_29_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1803_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1803_right : Option (Grid 12) := box27686_29_gram1803_rightRows.map Grid.ofRows
private theorem box27686_29_gram1803_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1803_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1803_right := by decide +kernel

private def box27686_29_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1803_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a68196718671405195417621984096b8617597838173807350739753914387a184a186715371405195417621984043a7a675617581738073507387a175a184a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1804_run0 : Option (Grid 12) := box27686_29_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1804_run0_eq : (box27686_29_gram1803_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a68196718671405195417621984096b8617597838173807350739753914387a184a186715371405195417621984043a7a675617581738073507387a175a184a154a1a471a3717621)) = box27686_29_gram1804_run0 := by decide +kernel

private def box27686_29_gram1804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1804_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a681967186714051))).map Grid.toRows)
private def box27686_29_gram1804_run32 : Option (Grid 12) := box27686_29_gram1804_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1804_run32_eq : (box27686_29_gram1804_run0.bind (run row27686Orientation.signs 20 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a681967186714051)) = box27686_29_gram1804_run32 := by decide +kernel

private theorem box27686_29_gram1804_run : box27686_29_gram1803_left.bind (run row27686Orientation.signs 52 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a68196718671405195417621984096b8617597838173807350739753914387a184a186715371405195417621984043a7a675617581738073507387a175a184a154a1a471a3717621) = box27686_29_gram1804_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a68196718671405195417621984096b8617597838173807350739753914387a184a186715371405195417621984043a7a675617581738073507387a175a184a154a1a471a3717621 box27686_29_gram1804_run0_eq (box27686_29_gram1804_run32_eq)

def box27686_29_gram1804 : Tree 12 := .close 52 0x86b996b898b696759783768186717621984086b996b898b661a5617587a184a1a68196718671405195417621984096b8617597838173807350739753914387a184a186715371405195417621984043a7a675617581738073507387a175a184a154a1a471a3717621
private theorem box27686_29_gram1804_checked : box27686_29_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1803_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1804_run (by decide +kernel)

private def box27686_29_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1803_right.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b66175967186717621984096b8617597838273817380739753914387a184a186715371405195417621984043a7617581738073507387a175a184a154a1a471a3717621))).map Grid.toRows)
private def box27686_29_gram1805_run0 : Option (Grid 12) := box27686_29_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1805_run0_eq : (box27686_29_gram1803_right.bind (run row27686Orientation.signs 32 0x608280726072706287a176816081826186b996b898b66175967186717621984096b8617597838273817380739753914387a184a186715371405195417621984043a7617581738073507387a175a184a154a1a471a3717621)) = box27686_29_gram1805_run0 := by decide +kernel

private def box27686_29_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1805_run0.bind (run row27686Orientation.signs 12 0x608280726072706287a176816081826186b996b898b66175))).map Grid.toRows)
private def box27686_29_gram1805_run32 : Option (Grid 12) := box27686_29_gram1805_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1805_run32_eq : (box27686_29_gram1805_run0.bind (run row27686Orientation.signs 12 0x608280726072706287a176816081826186b996b898b66175)) = box27686_29_gram1805_run32 := by decide +kernel

private theorem box27686_29_gram1805_run : box27686_29_gram1803_right.bind (run row27686Orientation.signs 44 0x608280726072706287a176816081826186b996b898b66175967186717621984096b8617597838273817380739753914387a184a186715371405195417621984043a7617581738073507387a175a184a154a1a471a3717621) = box27686_29_gram1805_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x608280726072706287a176816081826186b996b898b66175967186717621984096b8617597838273817380739753914387a184a186715371405195417621984043a7617581738073507387a175a184a154a1a471a3717621 box27686_29_gram1805_run0_eq (box27686_29_gram1805_run32_eq)

def box27686_29_gram1805 : Tree 12 := .close 44 0x608280726072706287a176816081826186b996b898b66175967186717621984096b8617597838273817380739753914387a184a186715371405195417621984043a7617581738073507387a175a184a154a1a471a3717621
private theorem box27686_29_gram1805_checked : box27686_29_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1803_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1805_run (by decide +kernel)

def box27686_29_gram1803 : Tree 12 := .split 30 0x84a7617587a176216175817387a176216175817387a1762161a581732173a65376539143635287a14051327043a752738173507387a1a37153717031 1 10 (102453057852047) box27686_29_gram1804 box27686_29_gram1805
private theorem box27686_29_gram1803_checked : box27686_29_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1799_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1803_run box27686_29_gram1803_left_eq box27686_29_gram1803_right_eq box27686_29_gram1804_checked box27686_29_gram1805_checked

def box27686_29_gram1799 : Tree 12 := .split 7 0x63725471327075a1a47176517031 3 7 (74241901894555) box27686_29_gram1800 box27686_29_gram1803
private theorem box27686_29_gram1799_checked : box27686_29_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1793_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1799_run box27686_29_gram1799_left_eq box27686_29_gram1799_right_eq box27686_29_gram1800_checked box27686_29_gram1803_checked

def box27686_29_gram1793 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram1794 box27686_29_gram1799
theorem box27686_29_gram1793_checked : box27686_29_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1792_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1793_run box27686_29_gram1793_left_eq box27686_29_gram1793_right_eq box27686_29_gram1794_checked box27686_29_gram1799_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
