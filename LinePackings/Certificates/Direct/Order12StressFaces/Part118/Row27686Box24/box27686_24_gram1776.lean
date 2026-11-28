module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1775_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_24_gram1776_run0 : Option (Grid 12) := box27686_24_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1776_run0_eq : (box27686_24_gram1775_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_24_gram1776_run0 := by decide +kernel

private theorem box27686_24_gram1776_run : box27686_24_gram1775_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_24_gram1776_run0 :=
  box27686_24_gram1776_run0_eq

private def box27686_24_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1776_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1776_left : Option (Grid 12) := box27686_24_gram1776_leftRows.map Grid.ofRows
private theorem box27686_24_gram1776_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1776_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1776_left := by decide +kernel

private def box27686_24_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1776_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1776_right : Option (Grid 12) := box27686_24_gram1776_rightRows.map Grid.ofRows
private theorem box27686_24_gram1776_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1776_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1776_right := by decide +kernel

private def box27686_24_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1776_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031))).map Grid.toRows)
private def box27686_24_gram1777_run0 : Option (Grid 12) := box27686_24_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1777_run0_eq : (box27686_24_gram1776_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031)) = box27686_24_gram1777_run0 := by decide +kernel

private theorem box27686_24_gram1777_run : box27686_24_gram1776_left.bind (run row27686Orientation.signs 7 0x9140637240313270914343717031) = box27686_24_gram1777_run0 :=
  box27686_24_gram1777_run0_eq

private def box27686_24_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1777_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1777_left : Option (Grid 12) := box27686_24_gram1777_leftRows.map Grid.ofRows
private theorem box27686_24_gram1777_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1777_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1777_left := by decide +kernel

private def box27686_24_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1777_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1777_right : Option (Grid 12) := box27686_24_gram1777_rightRows.map Grid.ofRows
private theorem box27686_24_gram1777_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1777_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1777_right := by decide +kernel

private def box27686_24_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1777_left.bind (run row27686Orientation.signs 32 0x8073819384718741984081935273807384713270a940984084938193a983a073a0517051503198408073507384715371a34184a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1778_run0 : Option (Grid 12) := box27686_24_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1778_run0_eq : (box27686_24_gram1777_left.bind (run row27686Orientation.signs 32 0x8073819384718741984081935273807384713270a940984084938193a983a073a0517051503198408073507384715371a34184a7a67587a387a175a1a471a371)) = box27686_24_gram1778_run0 := by decide +kernel

private theorem box27686_24_gram1778_run : box27686_24_gram1777_left.bind (run row27686Orientation.signs 32 0x8073819384718741984081935273807384713270a940984084938193a983a073a0517051503198408073507384715371a34184a7a67587a387a175a1a471a371) = box27686_24_gram1778_run0 :=
  box27686_24_gram1778_run0_eq

private def box27686_24_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1778_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1778_left : Option (Grid 12) := box27686_24_gram1778_leftRows.map Grid.ofRows
private theorem box27686_24_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1778_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1778_left := by decide +kernel

private def box27686_24_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1778_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1778_right : Option (Grid 12) := box27686_24_gram1778_rightRows.map Grid.ofRows
private theorem box27686_24_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1778_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1778_right := by decide +kernel

private def box27686_24_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1778_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a653765390436352705187415031403186213270a940914061a598a387a382a384938193a983a273827352732173a073a653914390436352a371537143718741703132709840))).map Grid.toRows)
private def box27686_24_gram1779_run0 : Option (Grid 12) := box27686_24_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1779_run0_eq : (box27686_24_gram1778_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a653765390436352705187415031403186213270a940914061a598a387a382a384938193a983a273827352732173a073a653914390436352a371537143718741703132709840)) = box27686_24_gram1779_run0 := by decide +kernel

private def box27686_24_gram1779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1779_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a65376539043))).map Grid.toRows)
private def box27686_24_gram1779_run32 : Option (Grid 12) := box27686_24_gram1779_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1779_run32_eq : (box27686_24_gram1779_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a65376539043)) = box27686_24_gram1779_run32 := by decide +kernel

private def box27686_24_gram1779_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1779_run32.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_24_gram1779_run64 : Option (Grid 12) := box27686_24_gram1779_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1779_run64_eq : (box27686_24_gram1779_run32.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_24_gram1779_run64 := by decide +kernel

private theorem box27686_24_gram1779_run : box27686_24_gram1778_left.bind (run row27686Orientation.signs 67 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a653765390436352705187415031403186213270a940914061a598a387a382a384938193a983a273827352732173a073a653914390436352a371537143718741703132709840) = box27686_24_gram1779_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a653765390436352705187415031403186213270a940914061a598a387a382a384938193a983a273827352732173a073a653914390436352a371537143718741703132709840 box27686_24_gram1779_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a65376539043 box27686_24_gram1779_run32_eq (box27686_24_gram1779_run64_eq))

def box27686_24_gram1779 : Tree 12 := .close 67 0x826186b996b898b696a561a598a3819382732173956287a196719571a621862192a03270a9409740914096b861a598a392a381939783a273827352732173a073a653765390436352705187415031403186213270a940914061a598a387a382a384938193a983a273827352732173a073a653914390436352a371537143718741703132709840
private theorem box27686_24_gram1779_checked : box27686_24_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1778_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1779_run (by decide +kernel)

private def box27686_24_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1778_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a381939783a2738273217363524031a62186213270a940914061a598a387a382a3a983a273827352732173a073a653914390436352a371637153714371874170313270))).map Grid.toRows)
private def box27686_24_gram1780_run0 : Option (Grid 12) := box27686_24_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1780_run0_eq : (box27686_24_gram1778_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a381939783a2738273217363524031a62186213270a940914061a598a387a382a3a983a273827352732173a073a653914390436352a371637153714371874170313270)) = box27686_24_gram1780_run0 := by decide +kernel

private def box27686_24_gram1780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1780_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a38193))).map Grid.toRows)
private def box27686_24_gram1780_run32 : Option (Grid 12) := box27686_24_gram1780_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1780_run32_eq : (box27686_24_gram1780_run0.bind (run row27686Orientation.signs 23 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a38193)) = box27686_24_gram1780_run32 := by decide +kernel

private theorem box27686_24_gram1780_run : box27686_24_gram1778_right.bind (run row27686Orientation.signs 55 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a381939783a2738273217363524031a62186213270a940914061a598a387a382a3a983a273827352732173a073a653914390436352a371637153714371874170313270) = box27686_24_gram1780_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a381939783a2738273217363524031a62186213270a940914061a598a387a382a3a983a273827352732173a073a653914390436352a371637153714371874170313270 box27686_24_gram1780_run0_eq (box27686_24_gram1780_run32_eq)

def box27686_24_gram1780 : Tree 12 := .close 55 0x70627681608186b996b896a561a598a38193807387a19571a6218621a9409740914086b996b861a598a396a381939783a2738273217363524031a62186213270a940914061a598a387a382a3a983a273827352732173a073a653914390436352a371637153714371874170313270
private theorem box27686_24_gram1780_checked : box27686_24_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1778_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1780_run (by decide +kernel)

def box27686_24_gram1778 : Tree 12 := .split 32 0x8073819384718741984081935273807384713270a940984084938193a983a073a0517051503198408073507384715371a34184a7a67587a387a175a1a471a371 3 7 (48816410066278) box27686_24_gram1779 box27686_24_gram1780
private theorem box27686_24_gram1778_checked : box27686_24_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1777_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1778_run box27686_24_gram1778_left_eq box27686_24_gram1778_right_eq box27686_24_gram1779_checked box27686_24_gram1780_checked

private def box27686_24_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1777_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1781_run0 : Option (Grid 12) := box27686_24_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1781_run0_eq : (box27686_24_gram1777_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371)) = box27686_24_gram1781_run0 := by decide +kernel

private theorem box27686_24_gram1781_run : box27686_24_gram1777_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371) = box27686_24_gram1781_run0 :=
  box27686_24_gram1781_run0_eq

private def box27686_24_gram1781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1781_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1781_left : Option (Grid 12) := box27686_24_gram1781_leftRows.map Grid.ofRows
private theorem box27686_24_gram1781_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1781_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1781_left := by decide +kernel

private def box27686_24_gram1781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1781_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1781_right : Option (Grid 12) := box27686_24_gram1781_rightRows.map Grid.ofRows
private theorem box27686_24_gram1781_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1781_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1781_right := by decide +kernel

private def box27686_24_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1781_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974096b861a5819384719731a6218621984061a58493a2738273817321738073a653765391439043635282a184713270984084a743a787a3527321738073a371537170313270))).map Grid.toRows)
private def box27686_24_gram1782_run0 : Option (Grid 12) := box27686_24_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1782_run0_eq : (box27686_24_gram1781_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862176219840974096b861a5819384719731a6218621984061a58493a2738273817321738073a653765391439043635282a184713270984084a743a787a3527321738073a371537170313270)) = box27686_24_gram1782_run0 := by decide +kernel

private def box27686_24_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1782_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69671862176219840974096b861a5))).map Grid.toRows)
private def box27686_24_gram1782_run32 : Option (Grid 12) := box27686_24_gram1782_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1782_run32_eq : (box27686_24_gram1782_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69671862176219840974096b861a5)) = box27686_24_gram1782_run32 := by decide +kernel

private theorem box27686_24_gram1782_run : box27686_24_gram1781_left.bind (run row27686Orientation.signs 42 0x86b996b898b69671862176219840974096b861a5819384719731a6218621984061a58493a2738273817321738073a653765391439043635282a184713270984084a743a787a3527321738073a371537170313270) = box27686_24_gram1782_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b69671862176219840974096b861a5819384719731a6218621984061a58493a2738273817321738073a653765391439043635282a184713270984084a743a787a3527321738073a371537170313270 box27686_24_gram1782_run0_eq (box27686_24_gram1782_run32_eq)

def box27686_24_gram1782 : Tree 12 := .close 42 0x86b996b898b69671862176219840974096b861a5819384719731a6218621984061a58493a2738273817321738073a653765391439043635282a184713270984084a743a787a3527321738073a371537170313270
private theorem box27686_24_gram1782_checked : box27686_24_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1781_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1782_run (by decide +kernel)

private def box27686_24_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1781_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740914061a592a384939783a2738273817321738073a65391439043635282a18471974140313270a940984084a743a787a352732173a0738073a371537170313270))).map Grid.toRows)
private def box27686_24_gram1783_run0 : Option (Grid 12) := box27686_24_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1783_run0_eq : (box27686_24_gram1781_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740914061a592a384939783a2738273817321738073a65391439043635282a18471974140313270a940984084a743a787a352732173a0738073a371537170313270)) = box27686_24_gram1783_run0 := by decide +kernel

private def box27686_24_gram1783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1783_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740))).map Grid.toRows)
private def box27686_24_gram1783_run32 : Option (Grid 12) := box27686_24_gram1783_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1783_run32_eq : (box27686_24_gram1783_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740)) = box27686_24_gram1783_run32 := by decide +kernel

private theorem box27686_24_gram1783_run : box27686_24_gram1781_right.bind (run row27686Orientation.signs 52 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740914061a592a384939783a2738273817321738073a65391439043635282a18471974140313270a940984084a743a787a352732173a0738073a371537170313270) = box27686_24_gram1783_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740914061a592a384939783a2738273817321738073a65391439043635282a18471974140313270a940984084a743a787a352732173a0738073a371537170313270 box27686_24_gram1783_run0_eq (box27686_24_gram1783_run32_eq)

def box27686_24_gram1783 : Tree 12 := .close 52 0x862186b996b898b661a59671a62186217621984096b861a5819376928471a621862192a098409740914061a592a384939783a2738273817321738073a65391439043635282a18471974140313270a940984084a743a787a352732173a0738073a371537170313270
private theorem box27686_24_gram1783_checked : box27686_24_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1781_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1783_run (by decide +kernel)

def box27686_24_gram1781 : Tree 12 := .split 4 0x87a375a1a471a371 3 7 (48816410066278) box27686_24_gram1782 box27686_24_gram1783
private theorem box27686_24_gram1781_checked : box27686_24_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1777_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1781_run box27686_24_gram1781_left_eq box27686_24_gram1781_right_eq box27686_24_gram1782_checked box27686_24_gram1783_checked

def box27686_24_gram1777 : Tree 12 := .split 7 0x9140637240313270914343717031 1 10 (128537770835581) box27686_24_gram1778 box27686_24_gram1781
private theorem box27686_24_gram1777_checked : box27686_24_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1776_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1777_run box27686_24_gram1777_left_eq box27686_24_gram1777_right_eq box27686_24_gram1778_checked box27686_24_gram1781_checked

private def box27686_24_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1776_right.bind (run row27686Orientation.signs 5 0x63724031327043717031))).map Grid.toRows)
private def box27686_24_gram1784_run0 : Option (Grid 12) := box27686_24_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1784_run0_eq : (box27686_24_gram1776_right.bind (run row27686Orientation.signs 5 0x63724031327043717031)) = box27686_24_gram1784_run0 := by decide +kernel

private theorem box27686_24_gram1784_run : box27686_24_gram1776_right.bind (run row27686Orientation.signs 5 0x63724031327043717031) = box27686_24_gram1784_run0 :=
  box27686_24_gram1784_run0_eq

private def box27686_24_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1784_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1784_left : Option (Grid 12) := box27686_24_gram1784_leftRows.map Grid.ofRows
private theorem box27686_24_gram1784_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1784_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1784_left := by decide +kernel

private def box27686_24_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1784_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1784_right : Option (Grid 12) := box27686_24_gram1784_rightRows.map Grid.ofRows
private theorem box27686_24_gram1784_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1784_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1784_right := by decide +kernel

private def box27686_24_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1784_left.bind (run row27686Orientation.signs 12 0x87a170519840527380735073537184a787a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1785_run0 : Option (Grid 12) := box27686_24_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1785_run0_eq : (box27686_24_gram1784_left.bind (run row27686Orientation.signs 12 0x87a170519840527380735073537184a787a375a1a471a371)) = box27686_24_gram1785_run0 := by decide +kernel

private theorem box27686_24_gram1785_run : box27686_24_gram1784_left.bind (run row27686Orientation.signs 12 0x87a170519840527380735073537184a787a375a1a471a371) = box27686_24_gram1785_run0 :=
  box27686_24_gram1785_run0_eq

private def box27686_24_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1785_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1785_left : Option (Grid 12) := box27686_24_gram1785_leftRows.map Grid.ofRows
private theorem box27686_24_gram1785_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1785_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1785_left := by decide +kernel

private def box27686_24_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1785_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1785_right : Option (Grid 12) := box27686_24_gram1785_rightRows.map Grid.ofRows
private theorem box27686_24_gram1785_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1785_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1785_right := by decide +kernel

private def box27686_24_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1785_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a596719731a621862176219840914096b861a584939783a2738273817321738073765398439143904387a18471a62186213270984084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1786_run0 : Option (Grid 12) := box27686_24_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1786_run0_eq : (box27686_24_gram1785_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a596719731a621862176219840914096b861a584939783a2738273817321738073765398439143904387a18471a62186213270984084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270)) = box27686_24_gram1786_run0 := by decide +kernel

private def box27686_24_gram1786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1786_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661a596719731a621862176219840914096b861a584939783))).map Grid.toRows)
private def box27686_24_gram1786_run32 : Option (Grid 12) := box27686_24_gram1786_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1786_run32_eq : (box27686_24_gram1786_run0.bind (run row27686Orientation.signs 16 0x826186b996b898b661a596719731a621862176219840914096b861a584939783)) = box27686_24_gram1786_run32 := by decide +kernel

private theorem box27686_24_gram1786_run : box27686_24_gram1785_left.bind (run row27686Orientation.signs 48 0x826186b996b898b661a596719731a621862176219840914096b861a584939783a2738273817321738073765398439143904387a18471a62186213270984084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270) = box27686_24_gram1786_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826186b996b898b661a596719731a621862176219840914096b861a584939783a2738273817321738073765398439143904387a18471a62186213270984084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270 box27686_24_gram1786_run0_eq (box27686_24_gram1786_run32_eq)

def box27686_24_gram1786 : Tree 12 := .close 48 0x826186b996b898b661a596719731a621862176219840914096b861a584939783a2738273817321738073765398439143904387a18471a62186213270984084a743a761a587a382a38493a273827381732173a6536352a3715371437170313270
private theorem box27686_24_gram1786_checked : box27686_24_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1785_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1786_run (by decide +kernel)

private def box27686_24_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1785_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661758193827387a196719731862176219840914096b861a5849397838273817321738073765398439143904384714031a62186213270984084a743a761a587a382a38493a273827381732173a6536352a371537170313270))).map Grid.toRows)
private def box27686_24_gram1787_run0 : Option (Grid 12) := box27686_24_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1787_run0_eq : (box27686_24_gram1785_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661758193827387a196719731862176219840914096b861a5849397838273817321738073765398439143904384714031a62186213270984084a743a761a587a382a38493a273827381732173a6536352a371537170313270)) = box27686_24_gram1787_run0 := by decide +kernel

private def box27686_24_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1787_run0.bind (run row27686Orientation.signs 16 0x862186b996b898b661758193827387a196719731862176219840914096b861a5))).map Grid.toRows)
private def box27686_24_gram1787_run32 : Option (Grid 12) := box27686_24_gram1787_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1787_run32_eq : (box27686_24_gram1787_run0.bind (run row27686Orientation.signs 16 0x862186b996b898b661758193827387a196719731862176219840914096b861a5)) = box27686_24_gram1787_run32 := by decide +kernel

private theorem box27686_24_gram1787_run : box27686_24_gram1785_right.bind (run row27686Orientation.signs 48 0x862186b996b898b661758193827387a196719731862176219840914096b861a5849397838273817321738073765398439143904384714031a62186213270984084a743a761a587a382a38493a273827381732173a6536352a371537170313270) = box27686_24_gram1787_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b898b661758193827387a196719731862176219840914096b861a5849397838273817321738073765398439143904384714031a62186213270984084a743a761a587a382a38493a273827381732173a6536352a371537170313270 box27686_24_gram1787_run0_eq (box27686_24_gram1787_run32_eq)

def box27686_24_gram1787 : Tree 12 := .close 48 0x862186b996b898b661758193827387a196719731862176219840914096b861a5849397838273817321738073765398439143904384714031a62186213270984084a743a761a587a382a38493a273827381732173a6536352a371537170313270
private theorem box27686_24_gram1787_checked : box27686_24_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1785_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1787_run (by decide +kernel)

def box27686_24_gram1785 : Tree 12 := .split 12 0x87a170519840527380735073537184a787a375a1a471a371 3 7 (48816410066278) box27686_24_gram1786 box27686_24_gram1787
private theorem box27686_24_gram1785_checked : box27686_24_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1784_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1785_run box27686_24_gram1785_left_eq box27686_24_gram1785_right_eq box27686_24_gram1786_checked box27686_24_gram1787_checked

private def box27686_24_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1784_right.bind (run row27686Orientation.signs 32 0x6175762161a5217376536352a621327061a5a273527321737051a621327061a5a273217350737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1788_run0 : Option (Grid 12) := box27686_24_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1788_run0_eq : (box27686_24_gram1784_right.bind (run row27686Orientation.signs 32 0x6175762161a5217376536352a621327061a5a273527321737051a621327061a5a273217350737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371)) = box27686_24_gram1788_run0 := by decide +kernel

private def box27686_24_gram1788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1788_run0.bind (run row27686Orientation.signs 10 0x6175762161a5217376536352a621327061a5a273))).map Grid.toRows)
private def box27686_24_gram1788_run32 : Option (Grid 12) := box27686_24_gram1788_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1788_run32_eq : (box27686_24_gram1788_run0.bind (run row27686Orientation.signs 10 0x6175762161a5217376536352a621327061a5a273)) = box27686_24_gram1788_run32 := by decide +kernel

private theorem box27686_24_gram1788_run : box27686_24_gram1784_right.bind (run row27686Orientation.signs 42 0x6175762161a5217376536352a621327061a5a273527321737051a621327061a5a273217350737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371) = box27686_24_gram1788_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6175762161a5217376536352a621327061a5a273527321737051a621327061a5a273217350737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371 box27686_24_gram1788_run0_eq (box27686_24_gram1788_run32_eq)

private def box27686_24_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1788_run32 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1788_left : Option (Grid 12) := box27686_24_gram1788_leftRows.map Grid.ofRows
private theorem box27686_24_gram1788_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1788_run32 0 0 3 7 (48816410066278) false = box27686_24_gram1788_left := by decide +kernel

private def box27686_24_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1788_run32 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1788_right : Option (Grid 12) := box27686_24_gram1788_rightRows.map Grid.ofRows
private theorem box27686_24_gram1788_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1788_run32 0 0 3 7 (48816410066278) true = box27686_24_gram1788_right := by decide +kernel

private def box27686_24_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1788_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a273827381732173807382a196717051973150314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270))).map Grid.toRows)
private def box27686_24_gram1789_run0 : Option (Grid 12) := box27686_24_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1789_run0_eq : (box27686_24_gram1788_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a273827381732173807382a196717051973150314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270)) = box27686_24_gram1789_run0 := by decide +kernel

private def box27686_24_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1789_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a2738273))).map Grid.toRows)
private def box27686_24_gram1789_run32 : Option (Grid 12) := box27686_24_gram1789_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1789_run32_eq : (box27686_24_gram1789_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a2738273)) = box27686_24_gram1789_run32 := by decide +kernel

private theorem box27686_24_gram1789_run : box27686_24_gram1788_left.bind (run row27686Orientation.signs 51 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a273827381732173807382a196717051973150314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270) = box27686_24_gram1789_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a273827381732173807382a196717051973150314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270 box27686_24_gram1789_run0_eq (box27686_24_gram1789_run32_eq)

def box27686_24_gram1789 : Tree 12 := .close 51 0x81628132826186b996b898b661a582739671a6218621762132709840914086b961a5a273827381732173807382a196717051973150314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a37153714371703176213270
private theorem box27686_24_gram1789_checked : box27686_24_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1788_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1789_run (by decide +kernel)

private def box27686_24_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1788_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a27382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a3714371703176213270))).map Grid.toRows)
private def box27686_24_gram1790_run0 : Option (Grid 12) := box27686_24_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1790_run0_eq : (box27686_24_gram1788_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a27382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a3714371703176213270)) = box27686_24_gram1790_run0 := by decide +kernel

private def box27686_24_gram1790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1790_run0.bind (run row27686Orientation.signs 22 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a2738273))).map Grid.toRows)
private def box27686_24_gram1790_run32 : Option (Grid 12) := box27686_24_gram1790_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1790_run32_eq : (box27686_24_gram1790_run0.bind (run row27686Orientation.signs 22 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a2738273)) = box27686_24_gram1790_run32 := by decide +kernel

private theorem box27686_24_gram1790_run : box27686_24_gram1788_right.bind (run row27686Orientation.signs 54 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a27382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a3714371703176213270) = box27686_24_gram1790_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a27382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a3714371703176213270 box27686_24_gram1790_run0_eq (box27686_24_gram1790_run32_eq)

def box27686_24_gram1790 : Tree 12 := .close 54 0x826186b996b898b661a582738173217387a196719731a6218621762132709840914086b961a58493a27382738173217380739143904382a19671705197314031a621762132709840914084a743a7617587a380a3a2732173a0738073507391439043a3714371703176213270
private theorem box27686_24_gram1790_checked : box27686_24_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1788_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1790_run (by decide +kernel)

def box27686_24_gram1788 : Tree 12 := .split 42 0x6175762161a5217376536352a621327061a5a273527321737051a621327061a5a273217350737051a621327061a5a27321735073a65363527051503132705273537170515041403143a787a175a154a1a471a371 3 7 (48816410066278) box27686_24_gram1789 box27686_24_gram1790
private theorem box27686_24_gram1788_checked : box27686_24_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1784_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1788_run box27686_24_gram1788_left_eq box27686_24_gram1788_right_eq box27686_24_gram1789_checked box27686_24_gram1790_checked

def box27686_24_gram1784 : Tree 12 := .split 5 0x63724031327043717031 1 10 (128537770835581) box27686_24_gram1785 box27686_24_gram1788
private theorem box27686_24_gram1784_checked : box27686_24_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1776_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1784_run box27686_24_gram1784_left_eq box27686_24_gram1784_right_eq box27686_24_gram1785_checked box27686_24_gram1788_checked

def box27686_24_gram1776 : Tree 12 := .split 2 0x92303270 1 7 (-60678974701468) box27686_24_gram1777 box27686_24_gram1784
theorem box27686_24_gram1776_checked : box27686_24_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1775_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1776_run box27686_24_gram1776_left_eq box27686_24_gram1776_right_eq box27686_24_gram1777_checked box27686_24_gram1784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
