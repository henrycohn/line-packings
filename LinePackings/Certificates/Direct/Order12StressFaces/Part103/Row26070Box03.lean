module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26070_3_start : Option (Grid 12) := box26070_3_startRows.map Grid.ofRows
private theorem box26070_3_start_eq : (some (angleStart row26070Pattern row26070Cuts (205265626766245, 205635062673177))) = box26070_3_start := by decide +kernel

private def box26070_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_start.bind (run row26070Orientation.signs 16 0x3271213032108193984021304081a19481938273507332719541984021303210))).map Grid.toRows)
private def box26070_3_gram0_run0 : Option (Grid 12) := box26070_3_gram0_run0Rows.map Grid.ofRows
private theorem box26070_3_gram0_run0_eq : (box26070_3_start.bind (run row26070Orientation.signs 16 0x3271213032108193984021304081a19481938273507332719541984021303210)) = box26070_3_gram0_run0 := by decide +kernel

private theorem box26070_3_gram0_run : box26070_3_start.bind (run row26070Orientation.signs 16 0x3271213032108193984021304081a19481938273507332719541984021303210) = box26070_3_gram0_run0 :=
  box26070_3_gram0_run0_eq

private def box26070_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram0_run0 0 0 1 10 (95614160328788) false).map Grid.toRows)
private def box26070_3_gram0_left : Option (Grid 12) := box26070_3_gram0_leftRows.map Grid.ofRows
private theorem box26070_3_gram0_left_eq : splitChild? row26070Orientation.signs box26070_3_gram0_run0 0 0 1 10 (95614160328788) false = box26070_3_gram0_left := by decide +kernel

private def box26070_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram0_run0 0 0 1 10 (95614160328788) true).map Grid.toRows)
private def box26070_3_gram0_right : Option (Grid 12) := box26070_3_gram0_rightRows.map Grid.ofRows
private theorem box26070_3_gram0_right_eq : splitChild? row26070Orientation.signs box26070_3_gram0_run0 0 0 1 10 (95614160328788) true = box26070_3_gram0_right := by decide +kernel

private def box26070_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram0_left.bind (run row26070Orientation.signs 13 0xa971a9809830a197a097a98770939783918371838173807387a1))).map Grid.toRows)
private def box26070_3_gram1_run0 : Option (Grid 12) := box26070_3_gram1_run0Rows.map Grid.ofRows
private theorem box26070_3_gram1_run0_eq : (box26070_3_gram0_left.bind (run row26070Orientation.signs 13 0xa971a9809830a197a097a98770939783918371838173807387a1)) = box26070_3_gram1_run0 := by decide +kernel

private theorem box26070_3_gram1_run : box26070_3_gram0_left.bind (run row26070Orientation.signs 13 0xa971a9809830a197a097a98770939783918371838173807387a1) = box26070_3_gram1_run0 :=
  box26070_3_gram1_run0_eq

def box26070_3_gram1 : Tree 12 := .close 13 0xa971a9809830a197a097a98770939783918371838173807387a1
private theorem box26070_3_gram1_checked : box26070_3_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box26070_3_gram1_run (by decide +kernel)

private def box26070_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210))).map Grid.toRows)
private def box26070_3_gram2_run0 : Option (Grid 12) := box26070_3_gram2_run0Rows.map Grid.ofRows
private theorem box26070_3_gram2_run0_eq : (box26070_3_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210)) = box26070_3_gram2_run0 := by decide +kernel

private theorem box26070_3_gram2_run : box26070_3_gram0_right.bind (run row26070Orientation.signs 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210) = box26070_3_gram2_run0 :=
  box26070_3_gram2_run0_eq

private def box26070_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram2_run0 0 0 3 10 (-92729208292159) false).map Grid.toRows)
private def box26070_3_gram2_left : Option (Grid 12) := box26070_3_gram2_leftRows.map Grid.ofRows
private theorem box26070_3_gram2_left_eq : splitChild? row26070Orientation.signs box26070_3_gram2_run0 0 0 3 10 (-92729208292159) false = box26070_3_gram2_left := by decide +kernel

private def box26070_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram2_run0 0 0 3 10 (-92729208292159) true).map Grid.toRows)
private def box26070_3_gram2_right : Option (Grid 12) := box26070_3_gram2_rightRows.map Grid.ofRows
private theorem box26070_3_gram2_right_eq : splitChild? row26070Orientation.signs box26070_3_gram2_run0 0 0 3 10 (-92729208292159) true = box26070_3_gram2_right := by decide +kernel

private def box26070_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram2_left.bind (run row26070Orientation.signs 16 0xb296b971b7219271819397839840b781b2814081957182718193978391a3a093))).map Grid.toRows)
private def box26070_3_gram3_run0 : Option (Grid 12) := box26070_3_gram3_run0Rows.map Grid.ofRows
private theorem box26070_3_gram3_run0_eq : (box26070_3_gram2_left.bind (run row26070Orientation.signs 16 0xb296b971b7219271819397839840b781b2814081957182718193978391a3a093)) = box26070_3_gram3_run0 := by decide +kernel

private theorem box26070_3_gram3_run : box26070_3_gram2_left.bind (run row26070Orientation.signs 16 0xb296b971b7219271819397839840b781b2814081957182718193978391a3a093) = box26070_3_gram3_run0 :=
  box26070_3_gram3_run0_eq

private def box26070_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram3_run0 0 0 3 10 (-121192606201585) false).map Grid.toRows)
private def box26070_3_gram3_left : Option (Grid 12) := box26070_3_gram3_leftRows.map Grid.ofRows
private theorem box26070_3_gram3_left_eq : splitChild? row26070Orientation.signs box26070_3_gram3_run0 0 0 3 10 (-121192606201585) false = box26070_3_gram3_left := by decide +kernel

private def box26070_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram3_run0 0 0 3 10 (-121192606201585) true).map Grid.toRows)
private def box26070_3_gram3_right : Option (Grid 12) := box26070_3_gram3_rightRows.map Grid.ofRows
private theorem box26070_3_gram3_right_eq : splitChild? row26070Orientation.signs box26070_3_gram3_run0 0 0 3 10 (-121192606201585) true = box26070_3_gram3_right := by decide +kernel

private def box26070_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram3_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_3_gram4_run0 : Option (Grid 12) := box26070_3_gram4_run0Rows.map Grid.ofRows
private theorem box26070_3_gram4_run0_eq : (box26070_3_gram3_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_3_gram4_run0 := by decide +kernel

private theorem box26070_3_gram4_run : box26070_3_gram3_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_3_gram4_run0 :=
  box26070_3_gram4_run0_eq

def box26070_3_gram4 : Tree 12 := .close 1 0xa031
private theorem box26070_3_gram4_checked : box26070_3_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box26070_3_gram4_run (by decide +kernel)

private def box26070_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram3_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a297a09792b6b296b975819397838073b28140818271b72198a084a092a0a940b29687a395a390a370a3a273a073b971b721))).map Grid.toRows)
private def box26070_3_gram5_run0 : Option (Grid 12) := box26070_3_gram5_run0Rows.map Grid.ofRows
private theorem box26070_3_gram5_run0_eq : (box26070_3_gram3_right.bind (run row26070Orientation.signs 32 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a297a09792b6b296b975819397838073b28140818271b72198a084a092a0a940b29687a395a390a370a3a273a073b971b721)) = box26070_3_gram5_run0 := by decide +kernel

private def box26070_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram5_run0.bind (run row26070Orientation.signs 8 0xb976b795b9757692b962b781b2819571))).map Grid.toRows)
private def box26070_3_gram5_run32 : Option (Grid 12) := box26070_3_gram5_run32Rows.map Grid.ofRows
private theorem box26070_3_gram5_run32_eq : (box26070_3_gram5_run0.bind (run row26070Orientation.signs 8 0xb976b795b9757692b962b781b2819571)) = box26070_3_gram5_run32 := by decide +kernel

private theorem box26070_3_gram5_run : box26070_3_gram3_right.bind (run row26070Orientation.signs 40 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a297a09792b6b296b975819397838073b28140818271b72198a084a092a0a940b29687a395a390a370a3a273a073b971b721) = box26070_3_gram5_run32 :=
  run_from_eq row26070Orientation.signs 32 8 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a297a09792b6b296b975819397838073b28140818271b72198a084a092a0a940b29687a395a390a370a3a273a073b971b721 box26070_3_gram5_run0_eq (box26070_3_gram5_run32_eq)

def box26070_3_gram5 : Tree 12 := .close 40 0xb976b795b9757692b962b781b28195718271b72192a082a0a290a94075a9a297a09792b6b296b975819397838073b28140818271b72198a084a092a0a940b29687a395a390a370a3a273a073b971b721
private theorem box26070_3_gram5_checked : box26070_3_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box26070_3_gram5_run (by decide +kernel)

def box26070_3_gram3 : Tree 12 := .split 16 0xb296b971b7219271819397839840b781b2814081957182718193978391a3a093 3 10 (-121192606201585) box26070_3_gram4 box26070_3_gram5
private theorem box26070_3_gram3_checked : box26070_3_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box26070_3_gram3_run box26070_3_gram3_left_eq box26070_3_gram3_right_eq box26070_3_gram4_checked box26070_3_gram5_checked

private def box26070_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram2_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_3_gram6_run0 : Option (Grid 12) := box26070_3_gram6_run0Rows.map Grid.ofRows
private theorem box26070_3_gram6_run0_eq : (box26070_3_gram2_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_3_gram6_run0 := by decide +kernel

private theorem box26070_3_gram6_run : box26070_3_gram2_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_3_gram6_run0 :=
  box26070_3_gram6_run0_eq

private def box26070_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram6_run0 0 0 1 10 (134468770529227) false).map Grid.toRows)
private def box26070_3_gram6_left : Option (Grid 12) := box26070_3_gram6_leftRows.map Grid.ofRows
private theorem box26070_3_gram6_left_eq : splitChild? row26070Orientation.signs box26070_3_gram6_run0 0 0 1 10 (134468770529227) false = box26070_3_gram6_left := by decide +kernel

private def box26070_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram6_run0 0 0 1 10 (134468770529227) true).map Grid.toRows)
private def box26070_3_gram6_right : Option (Grid 12) := box26070_3_gram6_rightRows.map Grid.ofRows
private theorem box26070_3_gram6_right_eq : splitChild? row26070Orientation.signs box26070_3_gram6_run0 0 0 1 10 (134468770529227) true = box26070_3_gram6_right := by decide +kernel

private def box26070_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram6_left.bind (run row26070Orientation.signs 32 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b9719571927140519541b72198405097b2969173b78181939783b97192714051b72198405097b781b28182714051954150978193709391739571978398404051954154a1a051))).map Grid.toRows)
private def box26070_3_gram7_run0 : Option (Grid 12) := box26070_3_gram7_run0Rows.map Grid.ofRows
private theorem box26070_3_gram7_run0_eq : (box26070_3_gram6_left.bind (run row26070Orientation.signs 32 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b9719571927140519541b72198405097b2969173b78181939783b97192714051b72198405097b781b28182714051954150978193709391739571978398404051954154a1a051)) = box26070_3_gram7_run0 := by decide +kernel

private def box26070_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram7_run0.bind (run row26070Orientation.signs 23 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b97195719271))).map Grid.toRows)
private def box26070_3_gram7_run32 : Option (Grid 12) := box26070_3_gram7_run32Rows.map Grid.ofRows
private theorem box26070_3_gram7_run32_eq : (box26070_3_gram7_run0.bind (run row26070Orientation.signs 23 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b97195719271)) = box26070_3_gram7_run32 := by decide +kernel

private theorem box26070_3_gram7_run : box26070_3_gram6_left.bind (run row26070Orientation.signs 55 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b9719571927140519541b72198405097b2969173b78181939783b97192714051b72198405097b781b28182714051954150978193709391739571978398404051954154a1a051) = box26070_3_gram7_run32 :=
  run_from_eq row26070Orientation.signs 32 23 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b9719571927140519541b72198405097b2969173b78181939783b97192714051b72198405097b781b28182714051954150978193709391739571978398404051954154a1a051 box26070_3_gram7_run0_eq (box26070_3_gram7_run32_eq)

private def box26070_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram7_run32 0 0 3 10 (-55317074110035) false).map Grid.toRows)
private def box26070_3_gram7_left : Option (Grid 12) := box26070_3_gram7_leftRows.map Grid.ofRows
private theorem box26070_3_gram7_left_eq : splitChild? row26070Orientation.signs box26070_3_gram7_run32 0 0 3 10 (-55317074110035) false = box26070_3_gram7_left := by decide +kernel

private def box26070_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_3_gram7_run32 0 0 3 10 (-55317074110035) true).map Grid.toRows)
private def box26070_3_gram7_right : Option (Grid 12) := box26070_3_gram7_rightRows.map Grid.ofRows
private theorem box26070_3_gram7_right_eq : splitChild? row26070Orientation.signs box26070_3_gram7_run32 0 0 3 10 (-55317074110035) true = box26070_3_gram7_right := by decide +kernel

private def box26070_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram7_left.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b72121809840b296819397839173b781b281b9719571927182714051b72198405097b29687a395a38193709397839173a073b781b281b9719571927182714051b7219840))).map Grid.toRows)
private def box26070_3_gram8_run0 : Option (Grid 12) := box26070_3_gram8_run0Rows.map Grid.ofRows
private theorem box26070_3_gram8_run0_eq : (box26070_3_gram7_left.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b72121809840b296819397839173b781b281b9719571927182714051b72198405097b29687a395a38193709397839173a073b781b281b9719571927182714051b7219840)) = box26070_3_gram8_run0 := by decide +kernel

private def box26070_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram8_run0.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b7212180))).map Grid.toRows)
private def box26070_3_gram8_run32 : Option (Grid 12) := box26070_3_gram8_run32Rows.map Grid.ofRows
private theorem box26070_3_gram8_run32_eq : (box26070_3_gram8_run0.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b7212180)) = box26070_3_gram8_run32 := by decide +kernel

private def box26070_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram8_run32.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b97581937093))).map Grid.toRows)
private def box26070_3_gram8_run64 : Option (Grid 12) := box26070_3_gram8_run64Rows.map Grid.ofRows
private theorem box26070_3_gram8_run64_eq : (box26070_3_gram8_run32.bind (run row26070Orientation.signs 32 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b97581937093)) = box26070_3_gram8_run64 := by decide +kernel

private def box26070_3_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram8_run64.bind (run row26070Orientation.signs 19 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b175))).map Grid.toRows)
private def box26070_3_gram8_run96 : Option (Grid 12) := box26070_3_gram8_run96Rows.map Grid.ofRows
private theorem box26070_3_gram8_run96_eq : (box26070_3_gram8_run64.bind (run row26070Orientation.signs 19 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b175)) = box26070_3_gram8_run96 := by decide +kernel

private theorem box26070_3_gram8_run : box26070_3_gram7_left.bind (run row26070Orientation.signs 115 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b72121809840b296819397839173b781b281b9719571927182714051b72198405097b29687a395a38193709397839173a073b781b281b9719571927182714051b7219840) = box26070_3_gram8_run96 :=
  run_from_eq row26070Orientation.signs 32 83 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b72121809840b296819397839173b781b281b9719571927182714051b72198405097b29687a395a38193709397839173a073b781b281b9719571927182714051b7219840 box26070_3_gram8_run0_eq (run_from_eq row26070Orientation.signs 32 51 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b7212180 box26070_3_gram8_run32_eq (run_from_eq row26070Orientation.signs 32 19 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b97581937093 box26070_3_gram8_run64_eq (box26070_3_gram8_run96_eq)))

def box26070_3_gram8 : Tree 12 := .close 115 0x312032a9a297219792b6b975b962b781b281957192718271b721a290218092b6b296b975b17581939783917382b1b781b281957192718271b7212180a9409840b296b975b175819397839173b2819571927182714051b721218098405097b296b975819370939783b2819571927182714051b721218098405097b296b9759173b2819571927182714051b72121805097b2968193709397839173b281b97192718271b72121809840b296819397839173b781b281b9719571927182714051b72198405097b29687a395a38193709397839173a073b781b281b9719571927182714051b7219840
private theorem box26070_3_gram8_checked : box26070_3_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box26070_3_gram8_run (by decide +kernel)

private def box26070_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram7_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_3_gram9_run0 : Option (Grid 12) := box26070_3_gram9_run0Rows.map Grid.ofRows
private theorem box26070_3_gram9_run0_eq : (box26070_3_gram7_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_3_gram9_run0 := by decide +kernel

private theorem box26070_3_gram9_run : box26070_3_gram7_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_3_gram9_run0 :=
  box26070_3_gram9_run0_eq

def box26070_3_gram9 : Tree 12 := .close 1 0x87a3
private theorem box26070_3_gram9_checked : box26070_3_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box26070_3_gram9_run (by decide +kernel)

def box26070_3_gram7 : Tree 12 := .split 55 0x5097b2968193709397839173b781b281b9719571927182714051b72198405097b296819370939783b9719571927140519541b72198405097b2969173b78181939783b97192714051b72198405097b781b28182714051954150978193709391739571978398404051954154a1a051 3 10 (-55317074110035) box26070_3_gram8 box26070_3_gram9
private theorem box26070_3_gram7_checked : box26070_3_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box26070_3_gram7_run box26070_3_gram7_left_eq box26070_3_gram7_right_eq box26070_3_gram8_checked box26070_3_gram9_checked

private def box26070_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_3_gram6_right.bind (run row26070Orientation.signs 8 0xb296b971b2719271b7a8b1a591a4ba81))).map Grid.toRows)
private def box26070_3_gram10_run0 : Option (Grid 12) := box26070_3_gram10_run0Rows.map Grid.ofRows
private theorem box26070_3_gram10_run0_eq : (box26070_3_gram6_right.bind (run row26070Orientation.signs 8 0xb296b971b2719271b7a8b1a591a4ba81)) = box26070_3_gram10_run0 := by decide +kernel

private theorem box26070_3_gram10_run : box26070_3_gram6_right.bind (run row26070Orientation.signs 8 0xb296b971b2719271b7a8b1a591a4ba81) = box26070_3_gram10_run0 :=
  box26070_3_gram10_run0_eq

def box26070_3_gram10 : Tree 12 := .close 8 0xb296b971b2719271b7a8b1a591a4ba81
private theorem box26070_3_gram10_checked : box26070_3_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box26070_3_gram10_run (by decide +kernel)

def box26070_3_gram6 : Tree 12 := .split 1 0x87a3 1 10 (134468770529227) box26070_3_gram7 box26070_3_gram10
private theorem box26070_3_gram6_checked : box26070_3_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box26070_3_gram6_run box26070_3_gram6_left_eq box26070_3_gram6_right_eq box26070_3_gram7_checked box26070_3_gram10_checked

def box26070_3_gram2 : Tree 12 := .split 19 0x21303210327121303210327121303210b271327121303210b7a8b1a591a4ba81327121303210 3 10 (-92729208292159) box26070_3_gram3 box26070_3_gram6
private theorem box26070_3_gram2_checked : box26070_3_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_3_gram2_run box26070_3_gram2_left_eq box26070_3_gram2_right_eq box26070_3_gram3_checked box26070_3_gram6_checked

def box26070_3_gram0 : Tree 12 := .split 16 0x3271213032108193984021304081a19481938273507332719541984021303210 1 10 (95614160328788) box26070_3_gram1 box26070_3_gram2
private theorem box26070_3_gram0_checked : box26070_3_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_3_start = true :=
  Tree.checkToFrom_split_eq box26070_3_gram0_run box26070_3_gram0_left_eq box26070_3_gram0_right_eq box26070_3_gram1_checked box26070_3_gram2_checked

def box26070_3 : CoherenceTree 12 := .box box26070_3_gram0

theorem box26070_3_checked : box26070_3.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26070_3_gram0)
    box26070_3_start_eq box26070_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
