module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram614_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_1_gram656_run0 : Option (Grid 12) := box27686_1_gram656_run0Rows.map Grid.ofRows
private theorem box27686_1_gram656_run0_eq : (box27686_1_gram614_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_1_gram656_run0 := by decide +kernel

private theorem box27686_1_gram656_run : box27686_1_gram614_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_1_gram656_run0 :=
  box27686_1_gram656_run0_eq

private def box27686_1_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram656_run0 0 0 3 7 (82722108124927) false).map Grid.toRows)
private def box27686_1_gram656_left : Option (Grid 12) := box27686_1_gram656_leftRows.map Grid.ofRows
private theorem box27686_1_gram656_left_eq : splitChild? row27686Orientation.signs box27686_1_gram656_run0 0 0 3 7 (82722108124927) false = box27686_1_gram656_left := by decide +kernel

private def box27686_1_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram656_run0 0 0 3 7 (82722108124927) true).map Grid.toRows)
private def box27686_1_gram656_right : Option (Grid 12) := box27686_1_gram656_rightRows.map Grid.ofRows
private theorem box27686_1_gram656_right_eq : splitChild? row27686Orientation.signs box27686_1_gram656_run0 0 0 3 7 (82722108124927) true = box27686_1_gram656_right := by decide +kernel

private def box27686_1_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram656_left.bind (run row27686Orientation.signs 2 0x547175a3))).map Grid.toRows)
private def box27686_1_gram657_run0 : Option (Grid 12) := box27686_1_gram657_run0Rows.map Grid.ofRows
private theorem box27686_1_gram657_run0_eq : (box27686_1_gram656_left.bind (run row27686Orientation.signs 2 0x547175a3)) = box27686_1_gram657_run0 := by decide +kernel

private theorem box27686_1_gram657_run : box27686_1_gram656_left.bind (run row27686Orientation.signs 2 0x547175a3) = box27686_1_gram657_run0 :=
  box27686_1_gram657_run0_eq

private def box27686_1_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram657_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram657_left : Option (Grid 12) := box27686_1_gram657_leftRows.map Grid.ofRows
private theorem box27686_1_gram657_left_eq : splitChild? row27686Orientation.signs box27686_1_gram657_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram657_left := by decide +kernel

private def box27686_1_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram657_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram657_right : Option (Grid 12) := box27686_1_gram657_rightRows.map Grid.ofRows
private theorem box27686_1_gram657_right_eq : splitChild? row27686Orientation.signs box27686_1_gram657_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram657_right := by decide +kernel

private def box27686_1_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram657_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_1_gram658_run0 : Option (Grid 12) := box27686_1_gram658_run0Rows.map Grid.ofRows
private theorem box27686_1_gram658_run0_eq : (box27686_1_gram657_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_1_gram658_run0 := by decide +kernel

private theorem box27686_1_gram658_run : box27686_1_gram657_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_1_gram658_run0 :=
  box27686_1_gram658_run0_eq

def box27686_1_gram658 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_1_gram658_checked : box27686_1_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram658_run (by decide +kernel)

private def box27686_1_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram657_right.bind (run row27686Orientation.signs 4 0x3270507395417031))).map Grid.toRows)
private def box27686_1_gram659_run0 : Option (Grid 12) := box27686_1_gram659_run0Rows.map Grid.ofRows
private theorem box27686_1_gram659_run0_eq : (box27686_1_gram657_right.bind (run row27686Orientation.signs 4 0x3270507395417031)) = box27686_1_gram659_run0 := by decide +kernel

private theorem box27686_1_gram659_run : box27686_1_gram657_right.bind (run row27686Orientation.signs 4 0x3270507395417031) = box27686_1_gram659_run0 :=
  box27686_1_gram659_run0_eq

private def box27686_1_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram659_run0 0 0 1 10 (180255825397704) false).map Grid.toRows)
private def box27686_1_gram659_left : Option (Grid 12) := box27686_1_gram659_leftRows.map Grid.ofRows
private theorem box27686_1_gram659_left_eq : splitChild? row27686Orientation.signs box27686_1_gram659_run0 0 0 1 10 (180255825397704) false = box27686_1_gram659_left := by decide +kernel

private def box27686_1_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram659_run0 0 0 1 10 (180255825397704) true).map Grid.toRows)
private def box27686_1_gram659_right : Option (Grid 12) := box27686_1_gram659_rightRows.map Grid.ofRows
private theorem box27686_1_gram659_right_eq : splitChild? row27686Orientation.signs box27686_1_gram659_run0 0 0 1 10 (180255825397704) true = box27686_1_gram659_right := by decide +kernel

private def box27686_1_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram659_left.bind (run row27686Orientation.signs 9 0x954054715431403143a761a575a1a471a051))).map Grid.toRows)
private def box27686_1_gram660_run0 : Option (Grid 12) := box27686_1_gram660_run0Rows.map Grid.ofRows
private theorem box27686_1_gram660_run0_eq : (box27686_1_gram659_left.bind (run row27686Orientation.signs 9 0x954054715431403143a761a575a1a471a051)) = box27686_1_gram660_run0 := by decide +kernel

private theorem box27686_1_gram660_run : box27686_1_gram659_left.bind (run row27686Orientation.signs 9 0x954054715431403143a761a575a1a471a051) = box27686_1_gram660_run0 :=
  box27686_1_gram660_run0_eq

private def box27686_1_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram660_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram660_left : Option (Grid 12) := box27686_1_gram660_leftRows.map Grid.ofRows
private theorem box27686_1_gram660_left_eq : splitChild? row27686Orientation.signs box27686_1_gram660_run0 0 0 3 7 (70578587032875) false = box27686_1_gram660_left := by decide +kernel

private def box27686_1_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram660_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram660_right : Option (Grid 12) := box27686_1_gram660_rightRows.map Grid.ofRows
private theorem box27686_1_gram660_right_eq : splitChild? row27686Orientation.signs box27686_1_gram660_run0 0 0 3 7 (70578587032875) true = box27686_1_gram660_right := by decide +kernel

private def box27686_1_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram660_left.bind (run row27686Orientation.signs 4 0xa273a341973143a7))).map Grid.toRows)
private def box27686_1_gram661_run0 : Option (Grid 12) := box27686_1_gram661_run0Rows.map Grid.ofRows
private theorem box27686_1_gram661_run0_eq : (box27686_1_gram660_left.bind (run row27686Orientation.signs 4 0xa273a341973143a7)) = box27686_1_gram661_run0 := by decide +kernel

private theorem box27686_1_gram661_run : box27686_1_gram660_left.bind (run row27686Orientation.signs 4 0xa273a341973143a7) = box27686_1_gram661_run0 :=
  box27686_1_gram661_run0_eq

private def box27686_1_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram661_run0 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram661_left : Option (Grid 12) := box27686_1_gram661_leftRows.map Grid.ofRows
private theorem box27686_1_gram661_left_eq : splitChild? row27686Orientation.signs box27686_1_gram661_run0 0 0 1 7 (-73523893501957) false = box27686_1_gram661_left := by decide +kernel

private def box27686_1_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram661_run0 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram661_right : Option (Grid 12) := box27686_1_gram661_rightRows.map Grid.ofRows
private theorem box27686_1_gram661_right_eq : splitChild? row27686Orientation.signs box27686_1_gram661_run0 0 0 1 7 (-73523893501957) true = box27686_1_gram661_right := by decide +kernel

private def box27686_1_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram661_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a6219140213061a5a62132a098409740213084a732a761a5a67587a375a38493a2735371a34140313270984084a743a732a787a38073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_1_gram662_run0 : Option (Grid 12) := box27686_1_gram662_run0Rows.map Grid.ofRows
private theorem box27686_1_gram662_run0_eq : (box27686_1_gram661_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a6219140213061a5a62132a098409740213084a732a761a5a67587a375a38493a2735371a34140313270984084a743a732a787a38073914375a1a471a37143717031)) = box27686_1_gram662_run0 := by decide +kernel

private def box27686_1_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram662_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a621))).map Grid.toRows)
private def box27686_1_gram662_run32 : Option (Grid 12) := box27686_1_gram662_run32Rows.map Grid.ofRows
private theorem box27686_1_gram662_run32_eq : (box27686_1_gram662_run0.bind (run row27686Orientation.signs 22 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a621)) = box27686_1_gram662_run32 := by decide +kernel

private theorem box27686_1_gram662_run : box27686_1_gram661_left.bind (run row27686Orientation.signs 54 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a6219140213061a5a62132a098409740213084a732a761a5a67587a375a38493a2735371a34140313270984084a743a732a787a38073914375a1a471a37143717031) = box27686_1_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a6219140213061a5a62132a098409740213084a732a761a5a67587a375a38493a2735371a34140313270984084a743a732a787a38073914375a1a471a37143717031 box27686_1_gram662_run0_eq (box27686_1_gram662_run32_eq)

def box27686_1_gram662 : Tree 12 := .close 54 0x63b8b39898b66375639475a39671647153718621762182a721a764a561a5879381939873a273827376a2a6219140213061a5a62132a098409740213084a732a761a5a67587a375a38493a2735371a34140313270984084a743a732a787a38073914375a1a471a37143717031
private theorem box27686_1_gram662_checked : box27686_1_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram661_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram662_run (by decide +kernel)

private def box27686_1_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram661_right.bind (run row27686Orientation.signs 32 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a372537142314031a62132a0a94098402130321084a743a732a721a761a5a67587a3a273a372a341403132a0213042a732a7a273a0738073a07275a1a471a3714371703132a0))).map Grid.toRows)
private def box27686_1_gram663_run0 : Option (Grid 12) := box27686_1_gram663_run0Rows.map Grid.ofRows
private theorem box27686_1_gram663_run0_eq : (box27686_1_gram661_right.bind (run row27686Orientation.signs 32 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a372537142314031a62132a0a94098402130321084a743a732a721a761a5a67587a3a273a372a341403132a0213042a732a7a273a0738073a07275a1a471a3714371703132a0)) = box27686_1_gram663_run0 := by decide +kernel

private def box27686_1_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram663_run0.bind (run row27686Orientation.signs 32 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a37253714231))).map Grid.toRows)
private def box27686_1_gram663_run32 : Option (Grid 12) := box27686_1_gram663_run32Rows.map Grid.ofRows
private theorem box27686_1_gram663_run32_eq : (box27686_1_gram663_run0.bind (run row27686Orientation.signs 32 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a37253714231)) = box27686_1_gram663_run32 := by decide +kernel

private def box27686_1_gram663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram663_run32.bind (run row27686Orientation.signs 4 0x7196917696756175))).map Grid.toRows)
private def box27686_1_gram663_run64 : Option (Grid 12) := box27686_1_gram663_run64Rows.map Grid.ofRows
private theorem box27686_1_gram663_run64_eq : (box27686_1_gram663_run32.bind (run row27686Orientation.signs 4 0x7196917696756175)) = box27686_1_gram663_run64 := by decide +kernel

private theorem box27686_1_gram663_run : box27686_1_gram661_right.bind (run row27686Orientation.signs 68 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a372537142314031a62132a0a94098402130321084a743a732a721a761a5a67587a3a273a372a341403132a0213042a732a7a273a0738073a07275a1a471a3714371703132a0) = box27686_1_gram663_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a372537142314031a62132a0a94098402130321084a743a732a721a761a5a67587a3a273a372a341403132a0213042a732a7a273a0738073a07275a1a471a3714371703132a0 box27686_1_gram663_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a37253714231 box27686_1_gram663_run32_eq (box27686_1_gram663_run64_eq))

def box27686_1_gram663 : Tree 12 := .close 68 0x7196917696756175976597a375a3a9839143a3729671957153717621a321a9409840974091402130321084a743a721a761a5a67597a375a390a3a983a2739143a472a372537142314031a62132a0a94098402130321084a743a732a721a761a5a67587a3a273a372a341403132a0213042a732a7a273a0738073a07275a1a471a3714371703132a0
private theorem box27686_1_gram663_checked : box27686_1_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram661_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram663_run (by decide +kernel)

def box27686_1_gram661 : Tree 12 := .split 4 0xa273a341973143a7 1 7 (-73523893501957) box27686_1_gram662 box27686_1_gram663
private theorem box27686_1_gram661_checked : box27686_1_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram660_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram661_run box27686_1_gram661_left_eq box27686_1_gram661_right_eq box27686_1_gram662_checked box27686_1_gram663_checked

private def box27686_1_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram660_right.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5a62132a02130a27332a0a27332a0a27332a0984097408493a2739143403132a0984084a743a732a787a3a273a351a05132a0a273807350739753537143717031))).map Grid.toRows)
private def box27686_1_gram664_run0 : Option (Grid 12) := box27686_1_gram664_run0Rows.map Grid.ofRows
private theorem box27686_1_gram664_run0_eq : (box27686_1_gram660_right.bind (run row27686Orientation.signs 32 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5a62132a02130a27332a0a27332a0a27332a0984097408493a2739143403132a0984084a743a732a787a3a273a351a05132a0a273807350739753537143717031)) = box27686_1_gram664_run0 := by decide +kernel

private def box27686_1_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram664_run0.bind (run row27686Orientation.signs 29 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5))).map Grid.toRows)
private def box27686_1_gram664_run32 : Option (Grid 12) := box27686_1_gram664_run32Rows.map Grid.ofRows
private theorem box27686_1_gram664_run32_eq : (box27686_1_gram664_run0.bind (run row27686Orientation.signs 29 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5)) = box27686_1_gram664_run32 := by decide +kernel

private theorem box27686_1_gram664_run : box27686_1_gram660_right.bind (run row27686Orientation.signs 61 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5a62132a02130a27332a0a27332a0a27332a0984097408493a2739143403132a0984084a743a732a787a3a273a351a05132a0a273807350739753537143717031) = box27686_1_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5a62132a02130a27332a0a27332a0a27332a0984097408493a2739143403132a0984084a743a732a787a3a273a351a05132a0a273807350739753537143717031 box27686_1_gram664_run0_eq (box27686_1_gram664_run32_eq)

private def box27686_1_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram664_run32 0 0 1 7 (-73523893501957) false).map Grid.toRows)
private def box27686_1_gram664_left : Option (Grid 12) := box27686_1_gram664_leftRows.map Grid.ofRows
private theorem box27686_1_gram664_left_eq : splitChild? row27686Orientation.signs box27686_1_gram664_run32 0 0 1 7 (-73523893501957) false = box27686_1_gram664_left := by decide +kernel

private def box27686_1_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram664_run32 0 0 1 7 (-73523893501957) true).map Grid.toRows)
private def box27686_1_gram664_right : Option (Grid 12) := box27686_1_gram664_rightRows.map Grid.ofRows
private theorem box27686_1_gram664_right_eq : splitChild? row27686Orientation.signs box27686_1_gram664_run32 0 0 1 7 (-73523893501957) true = box27686_1_gram664_right := by decide +kernel

private def box27686_1_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram664_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_1_gram665_run0 : Option (Grid 12) := box27686_1_gram665_run0Rows.map Grid.ofRows
private theorem box27686_1_gram665_run0_eq : (box27686_1_gram664_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_1_gram665_run0 := by decide +kernel

private theorem box27686_1_gram665_run : box27686_1_gram664_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_1_gram665_run0 :=
  box27686_1_gram665_run0_eq

def box27686_1_gram665 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_1_gram665_checked : box27686_1_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram665_run (by decide +kernel)

private def box27686_1_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram664_right.bind (run row27686Orientation.signs 32 0x9174916497a36493a983a372647163717621a321a94098402130321084a732a721a798b661a56394a273a0738073a072a6719671a4716471a37143718761a6517031862176212130))).map Grid.toRows)
private def box27686_1_gram666_run0 : Option (Grid 12) := box27686_1_gram666_run0Rows.map Grid.ofRows
private theorem box27686_1_gram666_run0_eq : (box27686_1_gram664_right.bind (run row27686Orientation.signs 32 0x9174916497a36493a983a372647163717621a321a94098402130321084a732a721a798b661a56394a273a0738073a072a6719671a4716471a37143718761a6517031862176212130)) = box27686_1_gram666_run0 := by decide +kernel

private def box27686_1_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram666_run0.bind (run row27686Orientation.signs 4 0x9174916497a36493))).map Grid.toRows)
private def box27686_1_gram666_run32 : Option (Grid 12) := box27686_1_gram666_run32Rows.map Grid.ofRows
private theorem box27686_1_gram666_run32_eq : (box27686_1_gram666_run0.bind (run row27686Orientation.signs 4 0x9174916497a36493)) = box27686_1_gram666_run32 := by decide +kernel

private theorem box27686_1_gram666_run : box27686_1_gram664_right.bind (run row27686Orientation.signs 36 0x9174916497a36493a983a372647163717621a321a94098402130321084a732a721a798b661a56394a273a0738073a072a6719671a4716471a37143718761a6517031862176212130) = box27686_1_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9174916497a36493a983a372647163717621a321a94098402130321084a732a721a798b661a56394a273a0738073a072a6719671a4716471a37143718761a6517031862176212130 box27686_1_gram666_run0_eq (box27686_1_gram666_run32_eq)

def box27686_1_gram666 : Tree 12 := .close 36 0x9174916497a36493a983a372647163717621a321a94098402130321084a732a721a798b661a56394a273a0738073a072a6719671a4716471a37143718761a6517031862176212130
private theorem box27686_1_gram666_checked : box27686_1_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram666_run (by decide +kernel)

def box27686_1_gram664 : Tree 12 := .split 61 0x86b998b6917661a59671a651917661a5a651a621862161a596718261a651a6218621762132a06175a273762161a5827376a264724231a62161a5a62132a02130a27332a0a27332a0a27332a0984097408493a2739143403132a0984084a743a732a787a3a273a351a05132a0a273807350739753537143717031 1 7 (-73523893501957) box27686_1_gram665 box27686_1_gram666
private theorem box27686_1_gram664_checked : box27686_1_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram664_run box27686_1_gram664_left_eq box27686_1_gram664_right_eq box27686_1_gram665_checked box27686_1_gram666_checked

def box27686_1_gram660 : Tree 12 := .split 9 0x954054715431403143a761a575a1a471a051 3 7 (70578587032875) box27686_1_gram661 box27686_1_gram664
private theorem box27686_1_gram660_checked : box27686_1_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram660_run box27686_1_gram660_left_eq box27686_1_gram660_right_eq box27686_1_gram661_checked box27686_1_gram664_checked

private def box27686_1_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram659_right.bind (run row27686Orientation.signs 8 0x312021a7a27332a032a7a273a351a051))).map Grid.toRows)
private def box27686_1_gram667_run0 : Option (Grid 12) := box27686_1_gram667_run0Rows.map Grid.ofRows
private theorem box27686_1_gram667_run0_eq : (box27686_1_gram659_right.bind (run row27686Orientation.signs 8 0x312021a7a27332a032a7a273a351a051)) = box27686_1_gram667_run0 := by decide +kernel

private theorem box27686_1_gram667_run : box27686_1_gram659_right.bind (run row27686Orientation.signs 8 0x312021a7a27332a032a7a273a351a051) = box27686_1_gram667_run0 :=
  box27686_1_gram667_run0_eq

def box27686_1_gram667 : Tree 12 := .close 8 0x312021a7a27332a032a7a273a351a051
private theorem box27686_1_gram667_checked : box27686_1_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram667_run (by decide +kernel)

def box27686_1_gram659 : Tree 12 := .split 4 0x3270507395417031 1 10 (180255825397704) box27686_1_gram660 box27686_1_gram667
private theorem box27686_1_gram659_checked : box27686_1_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram657_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram659_run box27686_1_gram659_left_eq box27686_1_gram659_right_eq box27686_1_gram660_checked box27686_1_gram667_checked

def box27686_1_gram657 : Tree 12 := .split 2 0x547175a3 1 7 (-85399659460456) box27686_1_gram658 box27686_1_gram659
private theorem box27686_1_gram657_checked : box27686_1_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram657_run box27686_1_gram657_left_eq box27686_1_gram657_right_eq box27686_1_gram658_checked box27686_1_gram659_checked

private def box27686_1_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram656_right.bind (run row27686Orientation.signs 11 0x42312130321043512130547143a732a775a3a2737531))).map Grid.toRows)
private def box27686_1_gram668_run0 : Option (Grid 12) := box27686_1_gram668_run0Rows.map Grid.ofRows
private theorem box27686_1_gram668_run0_eq : (box27686_1_gram656_right.bind (run row27686Orientation.signs 11 0x42312130321043512130547143a732a775a3a2737531)) = box27686_1_gram668_run0 := by decide +kernel

private theorem box27686_1_gram668_run : box27686_1_gram656_right.bind (run row27686Orientation.signs 11 0x42312130321043512130547143a732a775a3a2737531) = box27686_1_gram668_run0 :=
  box27686_1_gram668_run0_eq

private def box27686_1_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram668_run0 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram668_left : Option (Grid 12) := box27686_1_gram668_leftRows.map Grid.ofRows
private theorem box27686_1_gram668_left_eq : splitChild? row27686Orientation.signs box27686_1_gram668_run0 0 0 1 7 (-85399659460456) false = box27686_1_gram668_left := by decide +kernel

private def box27686_1_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram668_run0 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram668_right : Option (Grid 12) := box27686_1_gram668_rightRows.map Grid.ofRows
private theorem box27686_1_gram668_right_eq : splitChild? row27686Orientation.signs box27686_1_gram668_run0 0 0 1 7 (-85399659460456) true = box27686_1_gram668_right := by decide +kernel

private def box27686_1_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram668_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_1_gram669_run0 : Option (Grid 12) := box27686_1_gram669_run0Rows.map Grid.ofRows
private theorem box27686_1_gram669_run0_eq : (box27686_1_gram668_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_1_gram669_run0 := by decide +kernel

private theorem box27686_1_gram669_run : box27686_1_gram668_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_1_gram669_run0 :=
  box27686_1_gram669_run0_eq

def box27686_1_gram669 : Tree 12 := .close 2 0xa1757531
private theorem box27686_1_gram669_checked : box27686_1_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram669_run (by decide +kernel)

private def box27686_1_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram668_right.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a35273647253714271a35160212130321032a775a35371a3512130321075a35371a35132a775a35371a35175a35371a35175a35371a3515341543175a350735471537143717051))).map Grid.toRows)
private def box27686_1_gram670_run0 : Option (Grid 12) := box27686_1_gram670_run0Rows.map Grid.ofRows
private theorem box27686_1_gram670_run0_eq : (box27686_1_gram668_right.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a35273647253714271a35160212130321032a775a35371a3512130321075a35371a35132a775a35371a35175a35371a35175a35371a3515341543175a350735471537143717051)) = box27686_1_gram670_run0 := by decide +kernel

private def box27686_1_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram670_run0.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a3527364725371))).map Grid.toRows)
private def box27686_1_gram670_run32 : Option (Grid 12) := box27686_1_gram670_run32Rows.map Grid.ofRows
private theorem box27686_1_gram670_run32_eq : (box27686_1_gram670_run0.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a3527364725371)) = box27686_1_gram670_run32 := by decide +kernel

private def box27686_1_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram670_run32.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a273))).map Grid.toRows)
private def box27686_1_gram670_run64 : Option (Grid 12) := box27686_1_gram670_run64Rows.map Grid.ofRows
private theorem box27686_1_gram670_run64_eq : (box27686_1_gram670_run32.bind (run row27686Orientation.signs 32 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a273)) = box27686_1_gram670_run64 := by decide +kernel

private def box27686_1_gram670_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram670_run64.bind (run row27686Orientation.signs 3 0x32a7617575a3))).map Grid.toRows)
private def box27686_1_gram670_run96 : Option (Grid 12) := box27686_1_gram670_run96Rows.map Grid.ofRows
private theorem box27686_1_gram670_run96_eq : (box27686_1_gram670_run64.bind (run row27686Orientation.signs 3 0x32a7617575a3)) = box27686_1_gram670_run96 := by decide +kernel

private theorem box27686_1_gram670_run : box27686_1_gram668_right.bind (run row27686Orientation.signs 99 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a35273647253714271a35160212130321032a775a35371a3512130321075a35371a35132a775a35371a35175a35371a35175a35371a3515341543175a350735471537143717051) = box27686_1_gram670_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a35273647253714271a35160212130321032a775a35371a3512130321075a35371a35132a775a35371a35175a35371a35175a35371a3515341543175a350735471537143717051 box27686_1_gram670_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a3527364725371 box27686_1_gram670_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a273 box27686_1_gram670_run64_eq (box27686_1_gram670_run96_eq)))

private def box27686_1_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram670_run96 0 0 1 10 (177780337256447) false).map Grid.toRows)
private def box27686_1_gram670_left : Option (Grid 12) := box27686_1_gram670_leftRows.map Grid.ofRows
private theorem box27686_1_gram670_left_eq : splitChild? row27686Orientation.signs box27686_1_gram670_run96 0 0 1 10 (177780337256447) false = box27686_1_gram670_left := by decide +kernel

private def box27686_1_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram670_run96 0 0 1 10 (177780337256447) true).map Grid.toRows)
private def box27686_1_gram670_right : Option (Grid 12) := box27686_1_gram670_rightRows.map Grid.ofRows
private theorem box27686_1_gram670_right_eq : splitChild? row27686Orientation.signs box27686_1_gram670_run96 0 0 1 10 (177780337256447) true = box27686_1_gram670_right := by decide +kernel

private def box27686_1_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram670_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a35186217621632132a0a94098402130321084a742a732a761a5637587a3a27382738073a653703275a1a671a4715371a451a351a051503140317621632121303210))).map Grid.toRows)
private def box27686_1_gram671_run0 : Option (Grid 12) := box27686_1_gram671_run0Rows.map Grid.ofRows
private theorem box27686_1_gram671_run0_eq : (box27686_1_gram670_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a35186217621632132a0a94098402130321084a742a732a761a5637587a3a27382738073a653703275a1a671a4715371a451a351a051503140317621632121303210)) = box27686_1_gram671_run0 := by decide +kernel

private def box27686_1_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram671_run0.bind (run row27686Orientation.signs 20 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a351))).map Grid.toRows)
private def box27686_1_gram671_run32 : Option (Grid 12) := box27686_1_gram671_run32Rows.map Grid.ofRows
private theorem box27686_1_gram671_run32_eq : (box27686_1_gram671_run0.bind (run row27686Orientation.signs 20 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a351)) = box27686_1_gram671_run32 := by decide +kernel

private theorem box27686_1_gram671_run : box27686_1_gram670_left.bind (run row27686Orientation.signs 52 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a35186217621632132a0a94098402130321084a742a732a761a5637587a3a27382738073a653703275a1a671a4715371a451a351a051503140317621632121303210) = box27686_1_gram671_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a35186217621632132a0a94098402130321084a742a732a761a5637587a3a27382738073a653703275a1a671a4715371a451a351a051503140317621632121303210 box27686_1_gram671_run0_eq (box27686_1_gram671_run32_eq)

def box27686_1_gram671 : Tree 12 := .close 52 0xa283a2738273a382a37282612130321086b998b661a5217496a3a2738273a372a6714271a651a35186217621632132a0a94098402130321084a742a732a761a5637587a3a27382738073a653703275a1a671a4715371a451a351a051503140317621632121303210
private theorem box27686_1_gram671_checked : box27686_1_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram671_run (by decide +kernel)

private def box27686_1_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram670_right.bind (run row27686Orientation.signs 4 0x71a5a17575a3a351))).map Grid.toRows)
private def box27686_1_gram672_run0 : Option (Grid 12) := box27686_1_gram672_run0Rows.map Grid.ofRows
private theorem box27686_1_gram672_run0_eq : (box27686_1_gram670_right.bind (run row27686Orientation.signs 4 0x71a5a17575a3a351)) = box27686_1_gram672_run0 := by decide +kernel

private theorem box27686_1_gram672_run : box27686_1_gram670_right.bind (run row27686Orientation.signs 4 0x71a5a17575a3a351) = box27686_1_gram672_run0 :=
  box27686_1_gram672_run0_eq

def box27686_1_gram672 : Tree 12 := .close 4 0x71a5a17575a3a351
private theorem box27686_1_gram672_checked : box27686_1_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram672_run (by decide +kernel)

def box27686_1_gram670 : Tree 12 := .split 99 0x32a7617575a35371a35143517621213032a7617575a354715371a35176212130321082a732a761a587a375a3764253714271a3516431a6212130321032a761a5a17575a3a2736453635254715371a35143515231a62163212130321042a732a7a17575a3a2735273615254715371a451a351523121306320321032a7a17575a35273647253714271a35160212130321032a775a35371a3512130321075a35371a35132a775a35371a35175a35371a35175a35371a3515341543175a350735471537143717051 1 10 (177780337256447) box27686_1_gram671 box27686_1_gram672
private theorem box27686_1_gram670_checked : box27686_1_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram670_run box27686_1_gram670_left_eq box27686_1_gram670_right_eq box27686_1_gram671_checked box27686_1_gram672_checked

def box27686_1_gram668 : Tree 12 := .split 11 0x42312130321043512130547143a732a775a3a2737531 1 7 (-85399659460456) box27686_1_gram669 box27686_1_gram670
private theorem box27686_1_gram668_checked : box27686_1_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram668_run box27686_1_gram668_left_eq box27686_1_gram668_right_eq box27686_1_gram669_checked box27686_1_gram670_checked

def box27686_1_gram656 : Tree 12 := .split 2 0x75a1a351 3 7 (82722108124927) box27686_1_gram657 box27686_1_gram668
theorem box27686_1_gram656_checked : box27686_1_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram656_run box27686_1_gram656_left_eq box27686_1_gram656_right_eq box27686_1_gram657_checked box27686_1_gram668_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
