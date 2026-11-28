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
private def box27686_5_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram599_right.bind (run row27686Orientation.signs 7 0x923043719541437575a154717031))).map Grid.toRows)
private def box27686_5_gram617_run0 : Option (Grid 12) := box27686_5_gram617_run0Rows.map Grid.ofRows
private theorem box27686_5_gram617_run0_eq : (box27686_5_gram599_right.bind (run row27686Orientation.signs 7 0x923043719541437575a154717031)) = box27686_5_gram617_run0 := by decide +kernel

private theorem box27686_5_gram617_run : box27686_5_gram599_right.bind (run row27686Orientation.signs 7 0x923043719541437575a154717031) = box27686_5_gram617_run0 :=
  box27686_5_gram617_run0_eq

private def box27686_5_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram617_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram617_left : Option (Grid 12) := box27686_5_gram617_leftRows.map Grid.ofRows
private theorem box27686_5_gram617_left_eq : splitChild? row27686Orientation.signs box27686_5_gram617_run0 0 0 1 10 (134169114948800) false = box27686_5_gram617_left := by decide +kernel

private def box27686_5_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram617_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram617_right : Option (Grid 12) := box27686_5_gram617_rightRows.map Grid.ofRows
private theorem box27686_5_gram617_right_eq : splitChild? row27686Orientation.signs box27686_5_gram617_run0 0 0 1 10 (134169114948800) true = box27686_5_gram617_right := by decide +kernel

private def box27686_5_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram617_left.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_5_gram618_run0 : Option (Grid 12) := box27686_5_gram618_run0Rows.map Grid.ofRows
private theorem box27686_5_gram618_run0_eq : (box27686_5_gram617_left.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_5_gram618_run0 := by decide +kernel

private theorem box27686_5_gram618_run : box27686_5_gram617_left.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_5_gram618_run0 :=
  box27686_5_gram618_run0_eq

private def box27686_5_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram618_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram618_left : Option (Grid 12) := box27686_5_gram618_leftRows.map Grid.ofRows
private theorem box27686_5_gram618_left_eq : splitChild? row27686Orientation.signs box27686_5_gram618_run0 0 0 3 7 (23545753902577) false = box27686_5_gram618_left := by decide +kernel

private def box27686_5_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram618_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram618_right : Option (Grid 12) := box27686_5_gram618_rightRows.map Grid.ofRows
private theorem box27686_5_gram618_right_eq : splitChild? row27686Orientation.signs box27686_5_gram618_run0 0 0 3 7 (23545753902577) true = box27686_5_gram618_right := by decide +kernel

private def box27686_5_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram618_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321021732130321021732130321021733210217321303270))).map Grid.toRows)
private def box27686_5_gram619_run0 : Option (Grid 12) := box27686_5_gram619_run0Rows.map Grid.ofRows
private theorem box27686_5_gram619_run0_eq : (box27686_5_gram618_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321021732130321021732130321021733210217321303270)) = box27686_5_gram619_run0 := by decide +kernel

private theorem box27686_5_gram619_run : box27686_5_gram618_left.bind (run row27686Orientation.signs 17 0x21732130321021732130321021732130321021732130321021733210217321303270) = box27686_5_gram619_run0 :=
  box27686_5_gram619_run0_eq

private def box27686_5_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram619_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram619_left : Option (Grid 12) := box27686_5_gram619_leftRows.map Grid.ofRows
private theorem box27686_5_gram619_left_eq : splitChild? row27686Orientation.signs box27686_5_gram619_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram619_left := by decide +kernel

private def box27686_5_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram619_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram619_right : Option (Grid 12) := box27686_5_gram619_rightRows.map Grid.ofRows
private theorem box27686_5_gram619_right_eq : splitChild? row27686Orientation.signs box27686_5_gram619_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram619_right := by decide +kernel

private def box27686_5_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram619_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a18741a3419731a490a94084a791748493a9839783a083908398738173a07380918741a34184a0a490a940917487a38493a9839783a073807380919871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram620_run0 : Option (Grid 12) := box27686_5_gram620_run0Rows.map Grid.ofRows
private theorem box27686_5_gram620_run0_eq : (box27686_5_gram619_left.bind (run row27686Orientation.signs 32 0x93a8a387a983987387a18741a3419731a490a94084a791748493a9839783a083908398738173a07380918741a34184a0a490a940917487a38493a9839783a073807380919871a3419731403187a39143a471a37143717031)) = box27686_5_gram620_run0 := by decide +kernel

private def box27686_5_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram620_run0.bind (run row27686Orientation.signs 12 0x93a8a387a983987387a18741a3419731a490a94084a79174))).map Grid.toRows)
private def box27686_5_gram620_run32 : Option (Grid 12) := box27686_5_gram620_run32Rows.map Grid.ofRows
private theorem box27686_5_gram620_run32_eq : (box27686_5_gram620_run0.bind (run row27686Orientation.signs 12 0x93a8a387a983987387a18741a3419731a490a94084a79174)) = box27686_5_gram620_run32 := by decide +kernel

private theorem box27686_5_gram620_run : box27686_5_gram619_left.bind (run row27686Orientation.signs 44 0x93a8a387a983987387a18741a3419731a490a94084a791748493a9839783a083908398738173a07380918741a34184a0a490a940917487a38493a9839783a073807380919871a3419731403187a39143a471a37143717031) = box27686_5_gram620_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x93a8a387a983987387a18741a3419731a490a94084a791748493a9839783a083908398738173a07380918741a34184a0a490a940917487a38493a9839783a073807380919871a3419731403187a39143a471a37143717031 box27686_5_gram620_run0_eq (box27686_5_gram620_run32_eq)

def box27686_5_gram620 : Tree 12 := .close 44 0x93a8a387a983987387a18741a3419731a490a94084a791748493a9839783a083908398738173a07380918741a34184a0a490a940917487a38493a9839783a073807380919871a3419731403187a39143a471a37143717031
private theorem box27686_5_gram620_checked : box27686_5_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram620_run (by decide +kernel)

private def box27686_5_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram619_right.bind (run row27686Orientation.signs 32 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573a273827381732173a0738073a6536352987185715471a3419731403121306320321087a3527321739143607287a175a1a471a371637153714371703121303210))).map Grid.toRows)
private def box27686_5_gram621_run0 : Option (Grid 12) := box27686_5_gram621_run0Rows.map Grid.ofRows
private theorem box27686_5_gram621_run0_eq : (box27686_5_gram619_right.bind (run row27686Orientation.signs 32 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573a273827381732173a0738073a6536352987185715471a3419731403121306320321087a3527321739143607287a175a1a471a371637153714371703121303210)) = box27686_5_gram621_run0 := by decide +kernel

private def box27686_5_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram621_run0.bind (run row27686Orientation.signs 32 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573))).map Grid.toRows)
private def box27686_5_gram621_run32 : Option (Grid 12) := box27686_5_gram621_run32Rows.map Grid.ofRows
private theorem box27686_5_gram621_run32_eq : (box27686_5_gram621_run0.bind (run row27686Orientation.signs 32 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573)) = box27686_5_gram621_run32 := by decide +kernel

private def box27686_5_gram621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram621_run32.bind (run row27686Orientation.signs 12 0x719696a561a595749174a69397837692956287a196719731))).map Grid.toRows)
private def box27686_5_gram621_run64 : Option (Grid 12) := box27686_5_gram621_run64Rows.map Grid.ofRows
private theorem box27686_5_gram621_run64_eq : (box27686_5_gram621_run32.bind (run row27686Orientation.signs 12 0x719696a561a595749174a69397837692956287a196719731)) = box27686_5_gram621_run64 := by decide +kernel

private theorem box27686_5_gram621_run : box27686_5_gram619_right.bind (run row27686Orientation.signs 76 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573a273827381732173a0738073a6536352987185715471a3419731403121306320321087a3527321739143607287a175a1a471a371637153714371703121303210) = box27686_5_gram621_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573a273827381732173a0738073a6536352987185715471a3419731403121306320321087a3527321739143607287a175a1a471a371637153714371703121303210 box27686_5_gram621_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573 box27686_5_gram621_run32_eq (box27686_5_gram621_run64_eq))

def box27686_5_gram621 : Tree 12 := .close 76 0x719696a561a595749174a69397837692956287a1967197316321a9402130321096b861a5917492a390a3a98397839873a27352738173217376a297418741a6218621a940984091402130321084a561a587a38493a9838573a273827381732173a0738073a6536352987185715471a3419731403121306320321087a3527321739143607287a175a1a471a371637153714371703121303210
private theorem box27686_5_gram621_checked : box27686_5_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram619_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram621_run (by decide +kernel)

def box27686_5_gram619 : Tree 12 := .split 17 0x21732130321021732130321021732130321021732130321021733210217321303270 1 7 (-75229885023375) box27686_5_gram620 box27686_5_gram621
private theorem box27686_5_gram619_checked : box27686_5_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram618_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram619_run box27686_5_gram619_left_eq box27686_5_gram619_right_eq box27686_5_gram620_checked box27686_5_gram621_checked

private def box27686_5_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram618_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_5_gram622_run0 : Option (Grid 12) := box27686_5_gram622_run0Rows.map Grid.ofRows
private theorem box27686_5_gram622_run0_eq : (box27686_5_gram618_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_5_gram622_run0 := by decide +kernel

private theorem box27686_5_gram622_run : box27686_5_gram618_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_5_gram622_run0 :=
  box27686_5_gram622_run0_eq

private def box27686_5_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram622_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram622_left : Option (Grid 12) := box27686_5_gram622_leftRows.map Grid.ofRows
private theorem box27686_5_gram622_left_eq : splitChild? row27686Orientation.signs box27686_5_gram622_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram622_left := by decide +kernel

private def box27686_5_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram622_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram622_right : Option (Grid 12) := box27686_5_gram622_rightRows.map Grid.ofRows
private theorem box27686_5_gram622_right_eq : splitChild? row27686Orientation.signs box27686_5_gram622_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram622_right := by decide +kernel

private def box27686_5_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram622_left.bind (run row27686Orientation.signs 24 0xa094a084a9838073809184718741a341a490a94091748493a98397834031981087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram623_run0 : Option (Grid 12) := box27686_5_gram623_run0Rows.map Grid.ofRows
private theorem box27686_5_gram623_run0_eq : (box27686_5_gram622_left.bind (run row27686Orientation.signs 24 0xa094a084a9838073809184718741a341a490a94091748493a98397834031981087a3a07380739143a471a37143717031)) = box27686_5_gram623_run0 := by decide +kernel

private theorem box27686_5_gram623_run : box27686_5_gram622_left.bind (run row27686Orientation.signs 24 0xa094a084a9838073809184718741a341a490a94091748493a98397834031981087a3a07380739143a471a37143717031) = box27686_5_gram623_run0 :=
  box27686_5_gram623_run0_eq

def box27686_5_gram623 : Tree 12 := .close 24 0xa094a084a9838073809184718741a341a490a94091748493a98397834031981087a3a07380739143a471a37143717031
private theorem box27686_5_gram623_checked : box27686_5_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram622_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram623_run (by decide +kernel)

private def box27686_5_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram622_right.bind (run row27686Orientation.signs 32 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a27382735273817321738073a6539843635284718741504184a0321087a38493527381732173a073807363729871a341973150314031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram624_run0 : Option (Grid 12) := box27686_5_gram624_run0Rows.map Grid.ofRows
private theorem box27686_5_gram624_run0_eq : (box27686_5_gram622_right.bind (run row27686Orientation.signs 32 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a27382735273817321738073a6539843635284718741504184a0321087a38493527381732173a073807363729871a341973150314031327087a3914387a175a1a471a371537143717031)) = box27686_5_gram624_run0 := by decide +kernel

private def box27686_5_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram624_run0.bind (run row27686Orientation.signs 32 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a2738273527381732173))).map Grid.toRows)
private def box27686_5_gram624_run32 : Option (Grid 12) := box27686_5_gram624_run32Rows.map Grid.ofRows
private theorem box27686_5_gram624_run32_eq : (box27686_5_gram624_run0.bind (run row27686Orientation.signs 32 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a2738273527381732173)) = box27686_5_gram624_run32 := by decide +kernel

private def box27686_5_gram624_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram624_run32.bind (run row27686Orientation.signs 2 0x97617651))).map Grid.toRows)
private def box27686_5_gram624_run64 : Option (Grid 12) := box27686_5_gram624_run64Rows.map Grid.ofRows
private theorem box27686_5_gram624_run64_eq : (box27686_5_gram624_run32.bind (run row27686Orientation.signs 2 0x97617651)) = box27686_5_gram624_run64 := by decide +kernel

private theorem box27686_5_gram624_run : box27686_5_gram622_right.bind (run row27686Orientation.signs 66 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a27382735273817321738073a6539843635284718741504184a0321087a38493527381732173a073807363729871a341973150314031327087a3914387a175a1a471a371537143717031) = box27686_5_gram624_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a27382735273817321738073a6539843635284718741504184a0321087a38493527381732173a073807363729871a341973150314031327087a3914387a175a1a471a371537143717031 box27686_5_gram624_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a2738273527381732173 box27686_5_gram624_run32_eq (box27686_5_gram624_run64_eq))

def box27686_5_gram624 : Tree 12 := .close 66 0x9761765197317620961061a960a996b861a5a6859174978385739173605287a1857187419031a6218621a9409840914061a591748493a9839783a27382735273817321738073a6539843635284718741504184a0321087a38493527381732173a073807363729871a341973150314031327087a3914387a175a1a471a371537143717031
private theorem box27686_5_gram624_checked : box27686_5_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram622_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram624_run (by decide +kernel)

def box27686_5_gram622 : Tree 12 := .split 2 0x87a3a371 1 7 (-75229885023375) box27686_5_gram623 box27686_5_gram624
private theorem box27686_5_gram622_checked : box27686_5_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram622_run box27686_5_gram622_left_eq box27686_5_gram622_right_eq box27686_5_gram623_checked box27686_5_gram624_checked

def box27686_5_gram618 : Tree 12 := .split 3 0xa34175a1a471 3 7 (23545753902577) box27686_5_gram619 box27686_5_gram622
private theorem box27686_5_gram618_checked : box27686_5_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram618_run box27686_5_gram618_left_eq box27686_5_gram618_right_eq box27686_5_gram619_checked box27686_5_gram622_checked

private def box27686_5_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram617_right.bind (run row27686Orientation.signs 2 0xa471a941))).map Grid.toRows)
private def box27686_5_gram625_run0 : Option (Grid 12) := box27686_5_gram625_run0Rows.map Grid.ofRows
private theorem box27686_5_gram625_run0_eq : (box27686_5_gram617_right.bind (run row27686Orientation.signs 2 0xa471a941)) = box27686_5_gram625_run0 := by decide +kernel

private theorem box27686_5_gram625_run : box27686_5_gram617_right.bind (run row27686Orientation.signs 2 0xa471a941) = box27686_5_gram625_run0 :=
  box27686_5_gram625_run0_eq

private def box27686_5_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram625_run0 0 0 3 7 (23545753902577) false).map Grid.toRows)
private def box27686_5_gram625_left : Option (Grid 12) := box27686_5_gram625_leftRows.map Grid.ofRows
private theorem box27686_5_gram625_left_eq : splitChild? row27686Orientation.signs box27686_5_gram625_run0 0 0 3 7 (23545753902577) false = box27686_5_gram625_left := by decide +kernel

private def box27686_5_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram625_run0 0 0 3 7 (23545753902577) true).map Grid.toRows)
private def box27686_5_gram625_right : Option (Grid 12) := box27686_5_gram625_rightRows.map Grid.ofRows
private theorem box27686_5_gram625_right_eq : splitChild? row27686Orientation.signs box27686_5_gram625_run0 0 0 3 7 (23545753902577) true = box27686_5_gram625_right := by decide +kernel

private def box27686_5_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram625_left.bind (run row27686Orientation.signs 12 0x213032102173321021732130321021732130321021733270))).map Grid.toRows)
private def box27686_5_gram626_run0 : Option (Grid 12) := box27686_5_gram626_run0Rows.map Grid.ofRows
private theorem box27686_5_gram626_run0_eq : (box27686_5_gram625_left.bind (run row27686Orientation.signs 12 0x213032102173321021732130321021732130321021733270)) = box27686_5_gram626_run0 := by decide +kernel

private theorem box27686_5_gram626_run : box27686_5_gram625_left.bind (run row27686Orientation.signs 12 0x213032102173321021732130321021732130321021733270) = box27686_5_gram626_run0 :=
  box27686_5_gram626_run0_eq

private def box27686_5_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram626_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram626_left : Option (Grid 12) := box27686_5_gram626_leftRows.map Grid.ofRows
private theorem box27686_5_gram626_left_eq : splitChild? row27686Orientation.signs box27686_5_gram626_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram626_left := by decide +kernel

private def box27686_5_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram626_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram626_right : Option (Grid 12) := box27686_5_gram626_rightRows.map Grid.ofRows
private theorem box27686_5_gram626_right_eq : splitChild? row27686Orientation.signs box27686_5_gram626_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram626_right := by decide +kernel

private def box27686_5_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram626_left.bind (run row27686Orientation.signs 32 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a6219840321084a761a587938493a27321738073a65363528091987197409140321087a3527321736372a341973140313270914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_5_gram627_run0 : Option (Grid 12) := box27686_5_gram627_run0Rows.map Grid.ofRows
private theorem box27686_5_gram627_run0_eq : (box27686_5_gram626_left.bind (run row27686Orientation.signs 32 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a6219840321084a761a587938493a27321738073a65363528091987197409140321087a3527321736372a341973140313270914375a1a471a3716371537143717031)) = box27686_5_gram627_run0 := by decide +kernel

private def box27686_5_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram627_run0.bind (run row27686Orientation.signs 32 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a621))).map Grid.toRows)
private def box27686_5_gram627_run32 : Option (Grid 12) := box27686_5_gram627_run32Rows.map Grid.ofRows
private theorem box27686_5_gram627_run32_eq : (box27686_5_gram627_run0.bind (run row27686Orientation.signs 32 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a621)) = box27686_5_gram627_run32 := by decide +kernel

private def box27686_5_gram627_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram627_run32.bind (run row27686Orientation.signs 17 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b9))).map Grid.toRows)
private def box27686_5_gram627_run64 : Option (Grid 12) := box27686_5_gram627_run64Rows.map Grid.ofRows
private theorem box27686_5_gram627_run64_eq : (box27686_5_gram627_run32.bind (run row27686Orientation.signs 17 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b9)) = box27686_5_gram627_run64 := by decide +kernel

private theorem box27686_5_gram627_run : box27686_5_gram626_left.bind (run row27686Orientation.signs 81 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a6219840321084a761a587938493a27321738073a65363528091987197409140321087a3527321736372a341973140313270914375a1a471a3716371537143717031) = box27686_5_gram627_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a6219840321084a761a587938493a27321738073a65363528091987197409140321087a3527321736372a341973140313270914375a1a471a3716371537143717031 box27686_5_gram627_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a621 box27686_5_gram627_run32_eq (box27686_5_gram627_run64_eq))

def box27686_5_gram627 : Tree 12 := .close 81 0x98636372869176919861862186b996b898b661a5827396718261a6218621321086b99873a2738273217376a296718741a6219840321061a58493a273217376a28471a6219840321084a761a58793a2732173a6219840321084a761a587932173a6219840321084a761a587938493a27321738073a65363528091987197409140321087a3527321736372a341973140313270914375a1a471a3716371537143717031
private theorem box27686_5_gram627_checked : box27686_5_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram627_run (by decide +kernel)

private def box27686_5_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram626_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a38493a273217380739853a653765395436352857154715371a3415031403121306320321087a3527321739143607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_5_gram628_run0 : Option (Grid 12) := box27686_5_gram628_run0Rows.map Grid.ofRows
private theorem box27686_5_gram628_run0_eq : (box27686_5_gram626_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a38493a273217380739853a653765395436352857154715371a3415031403121306320321087a3527321739143607287a175a1a471a37153714371703121303210)) = box27686_5_gram628_run0 := by decide +kernel

private def box27686_5_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram628_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a3))).map Grid.toRows)
private def box27686_5_gram628_run32 : Option (Grid 12) := box27686_5_gram628_run32Rows.map Grid.ofRows
private theorem box27686_5_gram628_run32_eq : (box27686_5_gram628_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a3)) = box27686_5_gram628_run32 := by decide +kernel

private def box27686_5_gram628_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram628_run32.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621))).map Grid.toRows)
private def box27686_5_gram628_run64 : Option (Grid 12) := box27686_5_gram628_run64Rows.map Grid.ofRows
private theorem box27686_5_gram628_run64_eq : (box27686_5_gram628_run32.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621)) = box27686_5_gram628_run64 := by decide +kernel

private def box27686_5_gram628_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram628_run64.bind (run row27686Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27686_5_gram628_run96 : Option (Grid 12) := box27686_5_gram628_run96Rows.map Grid.ofRows
private theorem box27686_5_gram628_run96_eq : (box27686_5_gram628_run64.bind (run row27686Orientation.signs 1 0x63a9)) = box27686_5_gram628_run96 := by decide +kernel

private theorem box27686_5_gram628_run : box27686_5_gram626_right.bind (run row27686Orientation.signs 97 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a38493a273217380739853a653765395436352857154715371a3415031403121306320321087a3527321739143607287a175a1a471a37153714371703121303210) = box27686_5_gram628_run96 :=
  run_from_eq row27686Orientation.signs 32 65 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a38493a273217380739853a653765395436352857154715371a3415031403121306320321087a3527321739143607287a175a1a471a37153714371703121303210 box27686_5_gram628_run0_eq (run_from_eq row27686Orientation.signs 32 33 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a3 box27686_5_gram628_run32_eq (run_from_eq row27686Orientation.signs 32 1 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621 box27686_5_gram628_run64_eq (box27686_5_gram628_run96_eq)))

def box27686_5_gram628 : Tree 12 := .close 97 0x63a996b863b8b39898b663a5a67575a3a693a983a38296718261862176216321a9409840321086b984a798b661a5827321738732809196718261a051a62186217621321086b998b661a5a2738273217350739671a6218621762198402130321061a58493a27382732173807397419731a621984091402130321084a761a587a375a38493a273217380739853a653765395436352857154715371a3415031403121306320321087a3527321739143607287a175a1a471a37153714371703121303210
private theorem box27686_5_gram628_checked : box27686_5_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram628_run (by decide +kernel)

def box27686_5_gram626 : Tree 12 := .split 12 0x213032102173321021732130321021732130321021733270 1 7 (-75229885023375) box27686_5_gram627 box27686_5_gram628
private theorem box27686_5_gram626_checked : box27686_5_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram626_run box27686_5_gram626_left_eq box27686_5_gram626_right_eq box27686_5_gram627_checked box27686_5_gram628_checked

private def box27686_5_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram625_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_5_gram629_run0 : Option (Grid 12) := box27686_5_gram629_run0Rows.map Grid.ofRows
private theorem box27686_5_gram629_run0_eq : (box27686_5_gram625_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_5_gram629_run0 := by decide +kernel

private theorem box27686_5_gram629_run : box27686_5_gram625_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_5_gram629_run0 :=
  box27686_5_gram629_run0_eq

private def box27686_5_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram629_run0 0 0 1 7 (-75229885023375) false).map Grid.toRows)
private def box27686_5_gram629_left : Option (Grid 12) := box27686_5_gram629_leftRows.map Grid.ofRows
private theorem box27686_5_gram629_left_eq : splitChild? row27686Orientation.signs box27686_5_gram629_run0 0 0 1 7 (-75229885023375) false = box27686_5_gram629_left := by decide +kernel

private def box27686_5_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram629_run0 0 0 1 7 (-75229885023375) true).map Grid.toRows)
private def box27686_5_gram629_right : Option (Grid 12) := box27686_5_gram629_rightRows.map Grid.ofRows
private theorem box27686_5_gram629_right_eq : splitChild? row27686Orientation.signs box27686_5_gram629_run0 0 0 1 7 (-75229885023375) true = box27686_5_gram629_right := by decide +kernel

private def box27686_5_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram629_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873a621984084a761a587938493a65363529840974084a787a38493a27352732173807363725371a341973140313270981087a38073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram630_run0 : Option (Grid 12) := box27686_5_gram630_run0Rows.map Grid.ofRows
private theorem box27686_5_gram630_run0_eq : (box27686_5_gram629_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873a621984084a761a587938493a65363529840974084a787a38493a27352732173807363725371a341973140313270981087a38073914375a1a471a37143717031)) = box27686_5_gram630_run0 := by decide +kernel

private def box27686_5_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram630_run0.bind (run row27686Orientation.signs 16 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873))).map Grid.toRows)
private def box27686_5_gram630_run32 : Option (Grid 12) := box27686_5_gram630_run32Rows.map Grid.ofRows
private theorem box27686_5_gram630_run32_eq : (box27686_5_gram630_run0.bind (run row27686Orientation.signs 16 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873)) = box27686_5_gram630_run32 := by decide +kernel

private theorem box27686_5_gram630_run : box27686_5_gram629_left.bind (run row27686Orientation.signs 48 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873a621984084a761a587938493a65363529840974084a787a38493a27352732173807363725371a341973140313270981087a38073914375a1a471a37143717031) = box27686_5_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873a621984084a761a587938493a65363529840974084a787a38493a27352732173807363725371a341973140313270981087a38073914375a1a471a37143717031 box27686_5_gram630_run0_eq (box27686_5_gram630_run32_eq)

def box27686_5_gram630 : Tree 12 := .close 48 0x869186b996b898b661a59671a6218621762161a5827376a2a62161a587939873a621984084a761a587938493a65363529840974084a787a38493a27352732173807363725371a341973140313270981087a38073914375a1a471a37143717031
private theorem box27686_5_gram630_checked : box27686_5_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram630_run (by decide +kernel)

private def box27686_5_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram629_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a27321738073a65363529741973198409140321084a787a3849352732173807363725371a3414031327098539543914387a175a18571a4715471a371537143717031))).map Grid.toRows)
private def box27686_5_gram631_run0 : Option (Grid 12) := box27686_5_gram631_run0Rows.map Grid.ofRows
private theorem box27686_5_gram631_run0_eq : (box27686_5_gram629_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a27321738073a65363529741973198409140321084a787a3849352732173807363725371a3414031327098539543914387a175a18571a4715471a371537143717031)) = box27686_5_gram631_run0 := by decide +kernel

private def box27686_5_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram631_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a273))).map Grid.toRows)
private def box27686_5_gram631_run32 : Option (Grid 12) := box27686_5_gram631_run32Rows.map Grid.ofRows
private theorem box27686_5_gram631_run32_eq : (box27686_5_gram631_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a273)) = box27686_5_gram631_run32 := by decide +kernel

private def box27686_5_gram631_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram631_run32.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621984086b984a798b661a5))).map Grid.toRows)
private def box27686_5_gram631_run64 : Option (Grid 12) := box27686_5_gram631_run64Rows.map Grid.ofRows
private theorem box27686_5_gram631_run64_eq : (box27686_5_gram631_run32.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621984086b984a798b661a5)) = box27686_5_gram631_run64 := by decide +kernel

private theorem box27686_5_gram631_run : box27686_5_gram629_right.bind (run row27686Orientation.signs 74 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a27321738073a65363529741973198409140321084a787a3849352732173807363725371a3414031327098539543914387a175a18571a4715471a371537143717031) = box27686_5_gram631_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a27321738073a65363529741973198409140321084a787a3849352732173807363725371a3414031327098539543914387a175a18571a4715471a371537143717031 box27686_5_gram631_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a273 box27686_5_gram631_run32_eq (box27686_5_gram631_run64_eq))

def box27686_5_gram631 : Tree 12 := .close 74 0x63b996b8b39898b68621984086b984a798b661a521738732809196718261a621862176216321321086b998b661a5827321739671a62186217621321061a58493a2738273217376a2a6219840321061a58493a27321738073a65363529741973198409140321084a787a3849352732173807363725371a3414031327098539543914387a175a18571a4715471a371537143717031
private theorem box27686_5_gram631_checked : box27686_5_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram631_run (by decide +kernel)

def box27686_5_gram629 : Tree 12 := .split 2 0x87a3a341 1 7 (-75229885023375) box27686_5_gram630 box27686_5_gram631
private theorem box27686_5_gram629_checked : box27686_5_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram629_run box27686_5_gram629_left_eq box27686_5_gram629_right_eq box27686_5_gram630_checked box27686_5_gram631_checked

def box27686_5_gram625 : Tree 12 := .split 2 0xa471a941 3 7 (23545753902577) box27686_5_gram626 box27686_5_gram629
private theorem box27686_5_gram625_checked : box27686_5_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram625_run box27686_5_gram625_left_eq box27686_5_gram625_right_eq box27686_5_gram626_checked box27686_5_gram629_checked

def box27686_5_gram617 : Tree 12 := .split 7 0x923043719541437575a154717031 1 10 (134169114948800) box27686_5_gram618 box27686_5_gram625
theorem box27686_5_gram617_checked : box27686_5_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram599_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram617_run box27686_5_gram617_left_eq box27686_5_gram617_right_eq box27686_5_gram618_checked box27686_5_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
