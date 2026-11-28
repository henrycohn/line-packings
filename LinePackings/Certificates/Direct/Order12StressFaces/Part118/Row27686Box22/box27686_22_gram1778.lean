module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1777_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_22_gram1778_run0 : Option (Grid 12) := box27686_22_gram1778_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1778_run0_eq : (box27686_22_gram1777_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_22_gram1778_run0 := by decide +kernel

private theorem box27686_22_gram1778_run : box27686_22_gram1777_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_22_gram1778_run0 :=
  box27686_22_gram1778_run0_eq

private def box27686_22_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1778_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1778_left : Option (Grid 12) := box27686_22_gram1778_leftRows.map Grid.ofRows
private theorem box27686_22_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1778_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1778_left := by decide +kernel

private def box27686_22_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1778_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1778_right : Option (Grid 12) := box27686_22_gram1778_rightRows.map Grid.ofRows
private theorem box27686_22_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1778_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1778_right := by decide +kernel

private def box27686_22_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1778_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031))).map Grid.toRows)
private def box27686_22_gram1779_run0 : Option (Grid 12) := box27686_22_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1779_run0_eq : (box27686_22_gram1778_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031)) = box27686_22_gram1779_run0 := by decide +kernel

private theorem box27686_22_gram1779_run : box27686_22_gram1778_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031) = box27686_22_gram1779_run0 :=
  box27686_22_gram1779_run0_eq

private def box27686_22_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1779_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1779_left : Option (Grid 12) := box27686_22_gram1779_leftRows.map Grid.ofRows
private theorem box27686_22_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1779_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1779_left := by decide +kernel

private def box27686_22_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1779_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1779_right : Option (Grid 12) := box27686_22_gram1779_rightRows.map Grid.ofRows
private theorem box27686_22_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1779_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1779_right := by decide +kernel

private def box27686_22_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1779_left.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b3989174819397839173807387a1874198409174819397839173847187419174978387a18471874181939840849384a09840807384a787a387a175a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1780_run0 : Option (Grid 12) := box27686_22_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1780_run0_eq : (box27686_22_gram1779_left.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b3989174819397839173807387a1874198409174819397839173847187419174978387a18471874181939840849384a09840807384a787a387a175a1a471a371a051)) = box27686_22_gram1780_run0 := by decide +kernel

private def box27686_22_gram1780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1780_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b398))).map Grid.toRows)
private def box27686_22_gram1780_run32 : Option (Grid 12) := box27686_22_gram1780_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1780_run32_eq : (box27686_22_gram1780_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b398)) = box27686_22_gram1780_run32 := by decide +kernel

private def box27686_22_gram1780_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1780_run32.bind (run row27686Orientation.signs 22 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173))).map Grid.toRows)
private def box27686_22_gram1780_run64 : Option (Grid 12) := box27686_22_gram1780_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1780_run64_eq : (box27686_22_gram1780_run32.bind (run row27686Orientation.signs 22 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173)) = box27686_22_gram1780_run64 := by decide +kernel

private theorem box27686_22_gram1780_run : box27686_22_gram1779_left.bind (run row27686Orientation.signs 86 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b3989174819397839173807387a1874198409174819397839173847187419174978387a18471874181939840849384a09840807384a787a387a175a1a471a371a051) = box27686_22_gram1780_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b3989174819397839173807387a1874198409174819397839173847187419174978387a18471874181939840849384a09840807384a787a387a175a1a471a371a051 box27686_22_gram1780_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b398 box27686_22_gram1780_run32_eq (box27686_22_gram1780_run64_eq))

private def box27686_22_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1780_run64 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1780_left : Option (Grid 12) := box27686_22_gram1780_leftRows.map Grid.ofRows
private theorem box27686_22_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1780_run64 0 0 3 7 (71751657061631) false = box27686_22_gram1780_left := by decide +kernel

private def box27686_22_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1780_run64 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1780_right : Option (Grid 12) := box27686_22_gram1780_rightRows.map Grid.ofRows
private theorem box27686_22_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1780_run64 0 0 3 7 (71751657061631) true = box27686_22_gram1780_right := by decide +kernel

private def box27686_22_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1780_left.bind (run row27686Orientation.signs 30 0xb0626052b2815031b198b09852b6b265b1849174819397839873b2738273527391732173807387a1b781b57153718741973190317031849032709840))).map Grid.toRows)
private def box27686_22_gram1781_run0 : Option (Grid 12) := box27686_22_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1781_run0_eq : (box27686_22_gram1780_left.bind (run row27686Orientation.signs 30 0xb0626052b2815031b198b09852b6b265b1849174819397839873b2738273527391732173807387a1b781b57153718741973190317031849032709840)) = box27686_22_gram1781_run0 := by decide +kernel

private theorem box27686_22_gram1781_run : box27686_22_gram1780_left.bind (run row27686Orientation.signs 30 0xb0626052b2815031b198b09852b6b265b1849174819397839873b2738273527391732173807387a1b781b57153718741973190317031849032709840) = box27686_22_gram1781_run0 :=
  box27686_22_gram1781_run0_eq

def box27686_22_gram1781 : Tree 12 := .close 30 0xb0626052b2815031b198b09852b6b265b1849174819397839873b2738273527391732173807387a1b781b57153718741973190317031849032709840
private theorem box27686_22_gram1781_checked : box27686_22_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1780_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1781_run (by decide +kernel)

private def box27686_22_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1780_right.bind (run row27686Orientation.signs 20 0xb0626052b2815031b09852b6b2659873b273827352732173807387a1b781b5715371973187313270))).map Grid.toRows)
private def box27686_22_gram1782_run0 : Option (Grid 12) := box27686_22_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1782_run0_eq : (box27686_22_gram1780_right.bind (run row27686Orientation.signs 20 0xb0626052b2815031b09852b6b2659873b273827352732173807387a1b781b5715371973187313270)) = box27686_22_gram1782_run0 := by decide +kernel

private theorem box27686_22_gram1782_run : box27686_22_gram1780_right.bind (run row27686Orientation.signs 20 0xb0626052b2815031b09852b6b2659873b273827352732173807387a1b781b5715371973187313270) = box27686_22_gram1782_run0 :=
  box27686_22_gram1782_run0_eq

def box27686_22_gram1782 : Tree 12 := .close 20 0xb0626052b2815031b09852b6b2659873b273827352732173807387a1b781b5715371973187313270
private theorem box27686_22_gram1782_checked : box27686_22_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1780_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1782_run (by decide +kernel)

def box27686_22_gram1780 : Tree 12 := .split 86 0xb398b198b1849174819397839173807387a1b78184718741903184909840b1989174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a18471874190319840917481939783917387a184a18741917481939783b083917387a18471b3989174819397839173807387a1874198409174819397839173847187419174978387a18471874181939840849384a09840807384a787a387a175a1a471a371a051 3 7 (71751657061631) box27686_22_gram1781 box27686_22_gram1782
private theorem box27686_22_gram1780_checked : box27686_22_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1779_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1780_run box27686_22_gram1780_left_eq box27686_22_gram1780_right_eq box27686_22_gram1781_checked box27686_22_gram1782_checked

private def box27686_22_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1779_right.bind (run row27686Orientation.signs 10 0x84a0807384a743a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1783_run0 : Option (Grid 12) := box27686_22_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1783_run0_eq : (box27686_22_gram1779_right.bind (run row27686Orientation.signs 10 0x84a0807384a743a787a3a07375a1a471a371a051)) = box27686_22_gram1783_run0 := by decide +kernel

private theorem box27686_22_gram1783_run : box27686_22_gram1779_right.bind (run row27686Orientation.signs 10 0x84a0807384a743a787a3a07375a1a471a371a051) = box27686_22_gram1783_run0 :=
  box27686_22_gram1783_run0_eq

private def box27686_22_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1783_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1783_left : Option (Grid 12) := box27686_22_gram1783_leftRows.map Grid.ofRows
private theorem box27686_22_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1783_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1783_left := by decide +kernel

private def box27686_22_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1783_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1783_right : Option (Grid 12) := box27686_22_gram1783_rightRows.map Grid.ofRows
private theorem box27686_22_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1783_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1783_right := by decide +kernel

private def box27686_22_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1783_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a381938273a653635292a0a940984097409783a273527321738073984391439043637284714031327043a787a384938193765391436372a3715371437170319840))).map Grid.toRows)
private def box27686_22_gram1784_run0 : Option (Grid 12) := box27686_22_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1784_run0_eq : (box27686_22_gram1783_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a381938273a653635292a0a940984097409783a273527321738073984391439043637284714031327043a787a384938193765391436372a3715371437170319840)) = box27686_22_gram1784_run0 := by decide +kernel

private def box27686_22_gram1784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1784_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a3))).map Grid.toRows)
private def box27686_22_gram1784_run32 : Option (Grid 12) := box27686_22_gram1784_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1784_run32_eq : (box27686_22_gram1784_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a3)) = box27686_22_gram1784_run32 := by decide +kernel

private theorem box27686_22_gram1784_run : box27686_22_gram1783_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a381938273a653635292a0a940984097409783a273527321738073984391439043637284714031327043a787a384938193765391436372a3715371437170319840) = box27686_22_gram1784_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a381938273a653635292a0a940984097409783a273527321738073984391439043637284714031327043a787a384938193765391436372a3715371437170319840 box27686_22_gram1784_run0_eq (box27686_22_gram1784_run32_eq)

def box27686_22_gram1784 : Tree 12 := .close 55 0x63b996b8b39898b6967563759671957186217621984096b861a5978382738073769287a184a1a621862161a592a381938273a653635292a0a940984097409783a273527321738073984391439043637284714031327043a787a384938193765391436372a3715371437170319840
private theorem box27686_22_gram1784_checked : box27686_22_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1783_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1784_run (by decide +kernel)

private def box27686_22_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1783_right.bind (run row27686Orientation.signs 32 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073a6537653635287a184a19740849381935273217398439143904363728471403184a0327043a787a3849381938073765391436372a37153719731703132709840))).map Grid.toRows)
private def box27686_22_gram1785_run0 : Option (Grid 12) := box27686_22_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1785_run0_eq : (box27686_22_gram1783_right.bind (run row27686Orientation.signs 32 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073a6537653635287a184a19740849381935273217398439143904363728471403184a0327043a787a3849381938073765391436372a37153719731703132709840)) = box27686_22_gram1785_run0 := by decide +kernel

private def box27686_22_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1785_run0.bind (run row27686Orientation.signs 20 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073))).map Grid.toRows)
private def box27686_22_gram1785_run32 : Option (Grid 12) := box27686_22_gram1785_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1785_run32_eq : (box27686_22_gram1785_run0.bind (run row27686Orientation.signs 20 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073)) = box27686_22_gram1785_run32 := by decide +kernel

private theorem box27686_22_gram1785_run : box27686_22_gram1783_right.bind (run row27686Orientation.signs 52 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073a6537653635287a184a19740849381935273217398439143904363728471403184a0327043a787a3849381938073765391436372a37153719731703132709840) = box27686_22_gram1785_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073a6537653635287a184a19740849381935273217398439143904363728471403184a0327043a787a3849381938073765391436372a37153719731703132709840 box27686_22_gram1785_run0_eq (box27686_22_gram1785_run32_eq)

def box27686_22_gram1785 : Tree 12 := .close 52 0x409898b6967596718621762196b861a58273957184718741a6218621984061a59783a27382738073a6537653635287a184a19740849381935273217398439143904363728471403184a0327043a787a3849381938073765391436372a37153719731703132709840
private theorem box27686_22_gram1785_checked : box27686_22_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1785_run (by decide +kernel)

def box27686_22_gram1783 : Tree 12 := .split 10 0x84a0807384a743a787a3a07375a1a471a371a051 3 7 (71751657061631) box27686_22_gram1784 box27686_22_gram1785
private theorem box27686_22_gram1783_checked : box27686_22_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1779_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1783_run box27686_22_gram1783_left_eq box27686_22_gram1783_right_eq box27686_22_gram1784_checked box27686_22_gram1785_checked

def box27686_22_gram1779 : Tree 12 := .split 6 0x40315073914375a143717031 1 10 (128174959840615) box27686_22_gram1780 box27686_22_gram1783
private theorem box27686_22_gram1779_checked : box27686_22_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1778_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1779_run box27686_22_gram1779_left_eq box27686_22_gram1779_right_eq box27686_22_gram1780_checked box27686_22_gram1783_checked

private def box27686_22_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1778_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_22_gram1786_run0 : Option (Grid 12) := box27686_22_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1786_run0_eq : (box27686_22_gram1778_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_22_gram1786_run0 := by decide +kernel

private theorem box27686_22_gram1786_run : box27686_22_gram1778_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_22_gram1786_run0 :=
  box27686_22_gram1786_run0_eq

private def box27686_22_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1786_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1786_left : Option (Grid 12) := box27686_22_gram1786_leftRows.map Grid.ofRows
private theorem box27686_22_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1786_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1786_left := by decide +kernel

private def box27686_22_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1786_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1786_right : Option (Grid 12) := box27686_22_gram1786_rightRows.map Grid.ofRows
private theorem box27686_22_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1786_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1786_right := by decide +kernel

private def box27686_22_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1786_left.bind (run row27686Orientation.signs 29 0x9840765363728471807387a18193984084a084938073a0517051503132709840507391435371403184a743a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1787_run0 : Option (Grid 12) := box27686_22_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1787_run0_eq : (box27686_22_gram1786_left.bind (run row27686Orientation.signs 29 0x9840765363728471807387a18193984084a084938073a0517051503132709840507391435371403184a743a787a380a3a07387a175a1a471a371)) = box27686_22_gram1787_run0 := by decide +kernel

private theorem box27686_22_gram1787_run : box27686_22_gram1786_left.bind (run row27686Orientation.signs 29 0x9840765363728471807387a18193984084a084938073a0517051503132709840507391435371403184a743a787a380a3a07387a175a1a471a371) = box27686_22_gram1787_run0 :=
  box27686_22_gram1787_run0_eq

private def box27686_22_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1787_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1787_left : Option (Grid 12) := box27686_22_gram1787_leftRows.map Grid.ofRows
private theorem box27686_22_gram1787_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1787_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1787_left := by decide +kernel

private def box27686_22_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1787_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1787_right : Option (Grid 12) := box27686_22_gram1787_rightRows.map Grid.ofRows
private theorem box27686_22_gram1787_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1787_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1787_right := by decide +kernel

private def box27686_22_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1787_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58273807387a184719731a6218621984061a581939783a273827321738073a653765391439043635287a1847140313270984043a787a3849381935273807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1788_run0 : Option (Grid 12) := box27686_22_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1788_run0_eq : (box27686_22_gram1787_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58273807387a184719731a6218621984061a581939783a273827321738073a653765391439043635287a1847140313270984043a787a3849381935273807391436372a3715371437170313270)) = box27686_22_gram1788_run0 := by decide +kernel

private def box27686_22_gram1788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1788_run0.bind (run row27686Orientation.signs 13 0x98b6967186217621984096b861a58273807387a184719731a621))).map Grid.toRows)
private def box27686_22_gram1788_run32 : Option (Grid 12) := box27686_22_gram1788_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1788_run32_eq : (box27686_22_gram1788_run0.bind (run row27686Orientation.signs 13 0x98b6967186217621984096b861a58273807387a184719731a621)) = box27686_22_gram1788_run32 := by decide +kernel

private theorem box27686_22_gram1788_run : box27686_22_gram1787_left.bind (run row27686Orientation.signs 45 0x98b6967186217621984096b861a58273807387a184719731a6218621984061a581939783a273827321738073a653765391439043635287a1847140313270984043a787a3849381935273807391436372a3715371437170313270) = box27686_22_gram1788_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b6967186217621984096b861a58273807387a184719731a6218621984061a581939783a273827321738073a653765391439043635287a1847140313270984043a787a3849381935273807391436372a3715371437170313270 box27686_22_gram1788_run0_eq (box27686_22_gram1788_run32_eq)

def box27686_22_gram1788 : Tree 12 := .close 45 0x98b6967186217621984096b861a58273807387a184719731a6218621984061a581939783a273827321738073a653765391439043635287a1847140313270984043a787a3849381935273807391436372a3715371437170313270
private theorem box27686_22_gram1788_checked : box27686_22_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1787_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1788_run (by decide +kernel)

private def box27686_22_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1787_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984096b861a597838273807387a184719731a6218621984061a584938193a273827321738073a653765391439043635284714031327043a787a352736372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1789_run0 : Option (Grid 12) := box27686_22_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1789_run0_eq : (box27686_22_gram1787_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984096b861a597838273807387a184719731a6218621984061a584938193a273827321738073a653765391439043635284714031327043a787a352736372a3715371437170313270)) = box27686_22_gram1789_run0 := by decide +kernel

private def box27686_22_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1789_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759671957186217621984096b861a59783))).map Grid.toRows)
private def box27686_22_gram1789_run32 : Option (Grid 12) := box27686_22_gram1789_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1789_run32_eq : (box27686_22_gram1789_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759671957186217621984096b861a59783)) = box27686_22_gram1789_run32 := by decide +kernel

private theorem box27686_22_gram1789_run : box27686_22_gram1787_right.bind (run row27686Orientation.signs 44 0x86b996b898b696759671957186217621984096b861a597838273807387a184719731a6218621984061a584938193a273827321738073a653765391439043635284714031327043a787a352736372a3715371437170313270) = box27686_22_gram1789_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696759671957186217621984096b861a597838273807387a184719731a6218621984061a584938193a273827321738073a653765391439043635284714031327043a787a352736372a3715371437170313270 box27686_22_gram1789_run0_eq (box27686_22_gram1789_run32_eq)

def box27686_22_gram1789 : Tree 12 := .close 44 0x86b996b898b696759671957186217621984096b861a597838273807387a184719731a6218621984061a584938193a273827321738073a653765391439043635284714031327043a787a352736372a3715371437170313270
private theorem box27686_22_gram1789_checked : box27686_22_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1787_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1789_run (by decide +kernel)

def box27686_22_gram1787 : Tree 12 := .split 29 0x9840765363728471807387a18193984084a084938073a0517051503132709840507391435371403184a743a787a380a3a07387a175a1a471a371 3 7 (71751657061631) box27686_22_gram1788 box27686_22_gram1789
private theorem box27686_22_gram1787_checked : box27686_22_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1786_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1787_run box27686_22_gram1787_left_eq box27686_22_gram1787_right_eq box27686_22_gram1788_checked box27686_22_gram1789_checked

private def box27686_22_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1786_right.bind (run row27686Orientation.signs 10 0x87a176a2403143a787a3a273a07375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1790_run0 : Option (Grid 12) := box27686_22_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1790_run0_eq : (box27686_22_gram1786_right.bind (run row27686Orientation.signs 10 0x87a176a2403143a787a3a273a07375a1a471a371)) = box27686_22_gram1790_run0 := by decide +kernel

private theorem box27686_22_gram1790_run : box27686_22_gram1786_right.bind (run row27686Orientation.signs 10 0x87a176a2403143a787a3a273a07375a1a471a371) = box27686_22_gram1790_run0 :=
  box27686_22_gram1790_run0_eq

private def box27686_22_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1790_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1790_left : Option (Grid 12) := box27686_22_gram1790_leftRows.map Grid.ofRows
private theorem box27686_22_gram1790_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1790_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1790_left := by decide +kernel

private def box27686_22_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1790_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1790_right : Option (Grid 12) := box27686_22_gram1790_rightRows.map Grid.ofRows
private theorem box27686_22_gram1790_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1790_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1790_right := by decide +kernel

private def box27686_22_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1790_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8967561758193984396719571847197318621762184a061a584938193827321738073a653765391439043635282a140313270984084a743a787a352732173807390436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1791_run0 : Option (Grid 12) := box27686_22_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1791_run0_eq : (box27686_22_gram1790_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8967561758193984396719571847197318621762184a061a584938193827321738073a653765391439043635282a140313270984084a743a787a352732173807390436372a3715371437170313270)) = box27686_22_gram1791_run0 := by decide +kernel

private def box27686_22_gram1791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1791_run0.bind (run row27686Orientation.signs 14 0x98b6967186217621984086b996b89675617581939843967195718471))).map Grid.toRows)
private def box27686_22_gram1791_run32 : Option (Grid 12) := box27686_22_gram1791_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1791_run32_eq : (box27686_22_gram1791_run0.bind (run row27686Orientation.signs 14 0x98b6967186217621984086b996b89675617581939843967195718471)) = box27686_22_gram1791_run32 := by decide +kernel

private theorem box27686_22_gram1791_run : box27686_22_gram1790_left.bind (run row27686Orientation.signs 46 0x98b6967186217621984086b996b8967561758193984396719571847197318621762184a061a584938193827321738073a653765391439043635282a140313270984084a743a787a352732173807390436372a3715371437170313270) = box27686_22_gram1791_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b6967186217621984086b996b8967561758193984396719571847197318621762184a061a584938193827321738073a653765391439043635282a140313270984084a743a787a352732173807390436372a3715371437170313270 box27686_22_gram1791_run0_eq (box27686_22_gram1791_run32_eq)

def box27686_22_gram1791 : Tree 12 := .close 46 0x98b6967186217621984086b996b8967561758193984396719571847197318621762184a061a584938193827321738073a653765391439043635282a140313270984084a743a787a352732173807390436372a3715371437170313270
private theorem box27686_22_gram1791_checked : box27686_22_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1790_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1791_run (by decide +kernel)

private def box27686_22_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1790_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175827387a1967186217621984061a58193827380739843769287a1957184719731a62161a592a384938193a2732173a6539143635298a084a092a03270a94084a743a787a35273a07380736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1792_run0 : Option (Grid 12) := box27686_22_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1792_run0_eq : (box27686_22_gram1790_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175827387a1967186217621984061a58193827380739843769287a1957184719731a62161a592a384938193a2732173a6539143635298a084a092a03270a94084a743a787a35273a07380736372a072a3715371437170313270)) = box27686_22_gram1792_run0 := by decide +kernel

private def box27686_22_gram1792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1792_run0.bind (run row27686Orientation.signs 18 0x826186b996b898b696756175827387a1967186217621984061a581938273807398437692))).map Grid.toRows)
private def box27686_22_gram1792_run32 : Option (Grid 12) := box27686_22_gram1792_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1792_run32_eq : (box27686_22_gram1792_run0.bind (run row27686Orientation.signs 18 0x826186b996b898b696756175827387a1967186217621984061a581938273807398437692)) = box27686_22_gram1792_run32 := by decide +kernel

private theorem box27686_22_gram1792_run : box27686_22_gram1790_right.bind (run row27686Orientation.signs 50 0x826186b996b898b696756175827387a1967186217621984061a58193827380739843769287a1957184719731a62161a592a384938193a2732173a6539143635298a084a092a03270a94084a743a787a35273a07380736372a072a3715371437170313270) = box27686_22_gram1792_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826186b996b898b696756175827387a1967186217621984061a58193827380739843769287a1957184719731a62161a592a384938193a2732173a6539143635298a084a092a03270a94084a743a787a35273a07380736372a072a3715371437170313270 box27686_22_gram1792_run0_eq (box27686_22_gram1792_run32_eq)

def box27686_22_gram1792 : Tree 12 := .close 50 0x826186b996b898b696756175827387a1967186217621984061a58193827380739843769287a1957184719731a62161a592a384938193a2732173a6539143635298a084a092a03270a94084a743a787a35273a07380736372a072a3715371437170313270
private theorem box27686_22_gram1792_checked : box27686_22_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1790_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1792_run (by decide +kernel)

def box27686_22_gram1790 : Tree 12 := .split 10 0x87a176a2403143a787a3a273a07375a1a471a371 3 7 (71751657061631) box27686_22_gram1791 box27686_22_gram1792
private theorem box27686_22_gram1790_checked : box27686_22_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1786_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1790_run box27686_22_gram1790_left_eq box27686_22_gram1790_right_eq box27686_22_gram1791_checked box27686_22_gram1792_checked

def box27686_22_gram1786 : Tree 12 := .split 2 0xa0727031 1 10 (128174959840615) box27686_22_gram1787 box27686_22_gram1790
private theorem box27686_22_gram1786_checked : box27686_22_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1778_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1786_run box27686_22_gram1786_left_eq box27686_22_gram1786_right_eq box27686_22_gram1787_checked box27686_22_gram1790_checked

def box27686_22_gram1778 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-59722300216938) box27686_22_gram1779 box27686_22_gram1786
theorem box27686_22_gram1778_checked : box27686_22_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1777_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1778_run box27686_22_gram1778_left_eq box27686_22_gram1778_right_eq box27686_22_gram1779_checked box27686_22_gram1786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
