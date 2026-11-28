module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram778_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_12_gram779_run0 : Option (Grid 12) := box27686_12_gram779_run0Rows.map Grid.ofRows
private theorem box27686_12_gram779_run0_eq : (box27686_12_gram778_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_12_gram779_run0 := by decide +kernel

private theorem box27686_12_gram779_run : box27686_12_gram778_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_12_gram779_run0 :=
  box27686_12_gram779_run0_eq

private def box27686_12_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram779_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram779_left : Option (Grid 12) := box27686_12_gram779_leftRows.map Grid.ofRows
private theorem box27686_12_gram779_left_eq : splitChild? row27686Orientation.signs box27686_12_gram779_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram779_left := by decide +kernel

private def box27686_12_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram779_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram779_right : Option (Grid 12) := box27686_12_gram779_rightRows.map Grid.ofRows
private theorem box27686_12_gram779_right_eq : splitChild? row27686Orientation.signs box27686_12_gram779_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram779_right := by decide +kernel

private def box27686_12_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram779_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a1819340319840849321739143437198a084a08490a9803270a940983043a7a974a0738073a07287a1a471a37197317031))).map Grid.toRows)
private def box27686_12_gram780_run0 : Option (Grid 12) := box27686_12_gram780_run0Rows.map Grid.ofRows
private theorem box27686_12_gram780_run0_eq : (box27686_12_gram779_left.bind (run row27686Orientation.signs 32 0x81939174978387a181939174978387a181939174978387a1819340319840849321739143437198a084a08490a9803270a940983043a7a974a0738073a07287a1a471a37197317031)) = box27686_12_gram780_run0 := by decide +kernel

private def box27686_12_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram780_run0.bind (run row27686Orientation.signs 4 0x81939174978387a1))).map Grid.toRows)
private def box27686_12_gram780_run32 : Option (Grid 12) := box27686_12_gram780_run32Rows.map Grid.ofRows
private theorem box27686_12_gram780_run32_eq : (box27686_12_gram780_run0.bind (run row27686Orientation.signs 4 0x81939174978387a1)) = box27686_12_gram780_run32 := by decide +kernel

private theorem box27686_12_gram780_run : box27686_12_gram779_left.bind (run row27686Orientation.signs 36 0x81939174978387a181939174978387a181939174978387a1819340319840849321739143437198a084a08490a9803270a940983043a7a974a0738073a07287a1a471a37197317031) = box27686_12_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81939174978387a181939174978387a181939174978387a1819340319840849321739143437198a084a08490a9803270a940983043a7a974a0738073a07287a1a471a37197317031 box27686_12_gram780_run0_eq (box27686_12_gram780_run32_eq)

private def box27686_12_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram780_run32 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram780_left : Option (Grid 12) := box27686_12_gram780_leftRows.map Grid.ofRows
private theorem box27686_12_gram780_left_eq : splitChild? row27686Orientation.signs box27686_12_gram780_run32 0 0 1 10 (101493843031802) false = box27686_12_gram780_left := by decide +kernel

private def box27686_12_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram780_run32 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram780_right : Option (Grid 12) := box27686_12_gram780_rightRows.map Grid.ofRows
private theorem box27686_12_gram780_right_eq : splitChild? row27686Orientation.signs box27686_12_gram780_run32 0 0 1 10 (101493843031802) true = box27686_12_gram780_right := by decide +kernel

private def box27686_12_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram780_left.bind (run row27686Orientation.signs 32 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471954197319031849098409174b7939783b18391838173807387a184a190318490b39881939173547153719840b18491749783a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_12_gram781_run0 : Option (Grid 12) := box27686_12_gram781_run0Rows.map Grid.ofRows
private theorem box27686_12_gram781_run0_eq : (box27686_12_gram780_left.bind (run row27686Orientation.signs 32 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471954197319031849098409174b7939783b18391838173807387a184a190318490b39881939173547153719840b18491749783a273807387a175a184a1a471a371)) = box27686_12_gram781_run0 := by decide +kernel

private def box27686_12_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram781_run0.bind (run row27686Orientation.signs 32 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471))).map Grid.toRows)
private def box27686_12_gram781_run32 : Option (Grid 12) := box27686_12_gram781_run32Rows.map Grid.ofRows
private theorem box27686_12_gram781_run32_eq : (box27686_12_gram781_run0.bind (run row27686Orientation.signs 32 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471)) = box27686_12_gram781_run32 := by decide +kernel

private def box27686_12_gram781_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram781_run32.bind (run row27686Orientation.signs 5 0x52b65273b2a1ba81b198))).map Grid.toRows)
private def box27686_12_gram781_run64 : Option (Grid 12) := box27686_12_gram781_run64Rows.map Grid.ofRows
private theorem box27686_12_gram781_run64_eq : (box27686_12_gram781_run32.bind (run row27686Orientation.signs 5 0x52b65273b2a1ba81b198)) = box27686_12_gram781_run64 := by decide +kernel

private theorem box27686_12_gram781_run : box27686_12_gram780_left.bind (run row27686Orientation.signs 69 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471954197319031849098409174b7939783b18391838173807387a184a190318490b39881939173547153719840b18491749783a273807387a175a184a1a471a371) = box27686_12_gram781_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471954197319031849098409174b7939783b18391838173807387a184a190318490b39881939173547153719840b18491749783a273807387a175a184a1a471a371 box27686_12_gram781_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471 box27686_12_gram781_run32_eq (box27686_12_gram781_run64_eq))

def box27686_12_gram781 : Tree 12 := .close 69 0x52b65273b2a1ba81b198b597b197ba859174819397839183817387a1b7819571857185419731873184909840b198b597b197b18491748193978391738173807387a1b781408195718471954197319031849098409174b7939783b18391838173807387a184a190318490b39881939173547153719840b18491749783a273807387a175a184a1a471a371
private theorem box27686_12_gram781_checked : box27686_12_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram780_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram781_run (by decide +kernel)

private def box27686_12_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram780_right.bind (run row27686Orientation.signs 23 0x81939174978387a181939174978387a181939174978387a184a0819391435471403143a7a073807375a1a471a371))).map Grid.toRows)
private def box27686_12_gram782_run0 : Option (Grid 12) := box27686_12_gram782_run0Rows.map Grid.ofRows
private theorem box27686_12_gram782_run0_eq : (box27686_12_gram780_right.bind (run row27686Orientation.signs 23 0x81939174978387a181939174978387a181939174978387a184a0819391435471403143a7a073807375a1a471a371)) = box27686_12_gram782_run0 := by decide +kernel

private theorem box27686_12_gram782_run : box27686_12_gram780_right.bind (run row27686Orientation.signs 23 0x81939174978387a181939174978387a181939174978387a184a0819391435471403143a7a073807375a1a471a371) = box27686_12_gram782_run0 :=
  box27686_12_gram782_run0_eq

private def box27686_12_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram782_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram782_left : Option (Grid 12) := box27686_12_gram782_leftRows.map Grid.ofRows
private theorem box27686_12_gram782_left_eq : splitChild? row27686Orientation.signs box27686_12_gram782_run0 0 0 3 7 (92247434240107) false = box27686_12_gram782_left := by decide +kernel

private def box27686_12_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram782_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram782_right : Option (Grid 12) := box27686_12_gram782_rightRows.map Grid.ofRows
private theorem box27686_12_gram782_right_eq : splitChild? row27686Orientation.signs box27686_12_gram782_run0 0 0 3 7 (92247434240107) true = box27686_12_gram782_right := by decide +kernel

private def box27686_12_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram782_left.bind (run row27686Orientation.signs 32 0x98b69675867587a19671867195718571954197317621984096b886a561a5917481939783857321738073a6537692635287a1403184a092a03270a94098406320917484938193a9839783a2735273a07380739143a072607287a18471a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram783_run0 : Option (Grid 12) := box27686_12_gram783_run0Rows.map Grid.ofRows
private theorem box27686_12_gram783_run0_eq : (box27686_12_gram782_left.bind (run row27686Orientation.signs 32 0x98b69675867587a19671867195718571954197317621984096b886a561a5917481939783857321738073a6537692635287a1403184a092a03270a94098406320917484938193a9839783a2735273a07380739143a072607287a18471a3715371437170313270)) = box27686_12_gram783_run0 := by decide +kernel

private def box27686_12_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram783_run0.bind (run row27686Orientation.signs 19 0x98b69675867587a19671867195718571954197317621984096b886a561a59174819397838573))).map Grid.toRows)
private def box27686_12_gram783_run32 : Option (Grid 12) := box27686_12_gram783_run32Rows.map Grid.ofRows
private theorem box27686_12_gram783_run32_eq : (box27686_12_gram783_run0.bind (run row27686Orientation.signs 19 0x98b69675867587a19671867195718571954197317621984096b886a561a59174819397838573)) = box27686_12_gram783_run32 := by decide +kernel

private theorem box27686_12_gram783_run : box27686_12_gram782_left.bind (run row27686Orientation.signs 51 0x98b69675867587a19671867195718571954197317621984096b886a561a5917481939783857321738073a6537692635287a1403184a092a03270a94098406320917484938193a9839783a2735273a07380739143a072607287a18471a3715371437170313270) = box27686_12_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b69675867587a19671867195718571954197317621984096b886a561a5917481939783857321738073a6537692635287a1403184a092a03270a94098406320917484938193a9839783a2735273a07380739143a072607287a18471a3715371437170313270 box27686_12_gram783_run0_eq (box27686_12_gram783_run32_eq)

def box27686_12_gram783 : Tree 12 := .close 51 0x98b69675867587a19671867195718571954197317621984096b886a561a5917481939783857321738073a6537692635287a1403184a092a03270a94098406320917484938193a9839783a2735273a07380739143a072607287a18471a3715371437170313270
private theorem box27686_12_gram783_checked : box27686_12_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram783_run (by decide +kernel)

private def box27686_12_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram782_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857387a1967186719571857195419731762184a0984061a59174978381738073a6537692635287a184a092a0a940632084938193a273527321739143327043a79174a9839783a0738073a072607287a1a37153717031))).map Grid.toRows)
private def box27686_12_gram784_run0 : Option (Grid 12) := box27686_12_gram784_run0Rows.map Grid.ofRows
private theorem box27686_12_gram784_run0_eq : (box27686_12_gram782_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857387a1967186719571857195419731762184a0984061a59174978381738073a6537692635287a184a092a0a940632084938193a273527321739143327043a79174a9839783a0738073a072607287a1a37153717031)) = box27686_12_gram784_run0 := by decide +kernel

private def box27686_12_gram784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram784_run0.bind (run row27686Orientation.signs 16 0x409898b6967586759783857387a1967186719571857195419731762184a09840))).map Grid.toRows)
private def box27686_12_gram784_run32 : Option (Grid 12) := box27686_12_gram784_run32Rows.map Grid.ofRows
private theorem box27686_12_gram784_run32_eq : (box27686_12_gram784_run0.bind (run row27686Orientation.signs 16 0x409898b6967586759783857387a1967186719571857195419731762184a09840)) = box27686_12_gram784_run32 := by decide +kernel

private theorem box27686_12_gram784_run : box27686_12_gram782_right.bind (run row27686Orientation.signs 48 0x409898b6967586759783857387a1967186719571857195419731762184a0984061a59174978381738073a6537692635287a184a092a0a940632084938193a273527321739143327043a79174a9839783a0738073a072607287a1a37153717031) = box27686_12_gram784_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409898b6967586759783857387a1967186719571857195419731762184a0984061a59174978381738073a6537692635287a184a092a0a940632084938193a273527321739143327043a79174a9839783a0738073a072607287a1a37153717031 box27686_12_gram784_run0_eq (box27686_12_gram784_run32_eq)

def box27686_12_gram784 : Tree 12 := .close 48 0x409898b6967586759783857387a1967186719571857195419731762184a0984061a59174978381738073a6537692635287a184a092a0a940632084938193a273527321739143327043a79174a9839783a0738073a072607287a1a37153717031
private theorem box27686_12_gram784_checked : box27686_12_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram782_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram784_run (by decide +kernel)

def box27686_12_gram782 : Tree 12 := .split 23 0x81939174978387a181939174978387a181939174978387a184a0819391435471403143a7a073807375a1a471a371 3 7 (92247434240107) box27686_12_gram783 box27686_12_gram784
private theorem box27686_12_gram782_checked : box27686_12_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram780_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram782_run box27686_12_gram782_left_eq box27686_12_gram782_right_eq box27686_12_gram783_checked box27686_12_gram784_checked

def box27686_12_gram780 : Tree 12 := .split 36 0x81939174978387a181939174978387a181939174978387a1819340319840849321739143437198a084a08490a9803270a940983043a7a974a0738073a07287a1a471a37197317031 1 10 (101493843031802) box27686_12_gram781 box27686_12_gram782
private theorem box27686_12_gram780_checked : box27686_12_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram779_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram780_run box27686_12_gram780_left_eq box27686_12_gram780_right_eq box27686_12_gram781_checked box27686_12_gram782_checked

private def box27686_12_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram779_right.bind (run row27686Orientation.signs 3 0x547176517031))).map Grid.toRows)
private def box27686_12_gram785_run0 : Option (Grid 12) := box27686_12_gram785_run0Rows.map Grid.ofRows
private theorem box27686_12_gram785_run0_eq : (box27686_12_gram779_right.bind (run row27686Orientation.signs 3 0x547176517031)) = box27686_12_gram785_run0 := by decide +kernel

private theorem box27686_12_gram785_run : box27686_12_gram779_right.bind (run row27686Orientation.signs 3 0x547176517031) = box27686_12_gram785_run0 :=
  box27686_12_gram785_run0_eq

private def box27686_12_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram785_run0 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram785_left : Option (Grid 12) := box27686_12_gram785_leftRows.map Grid.ofRows
private theorem box27686_12_gram785_left_eq : splitChild? row27686Orientation.signs box27686_12_gram785_run0 0 0 1 10 (101493843031802) false = box27686_12_gram785_left := by decide +kernel

private def box27686_12_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram785_run0 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram785_right : Option (Grid 12) := box27686_12_gram785_rightRows.map Grid.ofRows
private theorem box27686_12_gram785_right_eq : splitChild? row27686Orientation.signs box27686_12_gram785_run0 0 0 1 10 (101493843031802) true = box27686_12_gram785_right := by decide +kernel

private def box27686_12_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram785_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram786_run0 : Option (Grid 12) := box27686_12_gram786_run0Rows.map Grid.ofRows
private theorem box27686_12_gram786_run0_eq : (box27686_12_gram785_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471)) = box27686_12_gram786_run0 := by decide +kernel

private theorem box27686_12_gram786_run : box27686_12_gram785_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471) = box27686_12_gram786_run0 :=
  box27686_12_gram786_run0_eq

private def box27686_12_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram786_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram786_left : Option (Grid 12) := box27686_12_gram786_leftRows.map Grid.ofRows
private theorem box27686_12_gram786_left_eq : splitChild? row27686Orientation.signs box27686_12_gram786_run0 0 0 3 7 (92247434240107) false = box27686_12_gram786_left := by decide +kernel

private def box27686_12_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram786_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram786_right : Option (Grid 12) := box27686_12_gram786_rightRows.map Grid.ofRows
private theorem box27686_12_gram786_right_eq : splitChild? row27686Orientation.signs box27686_12_gram786_run0 0 0 3 7 (92247434240107) true = box27686_12_gram786_right := by decide +kernel

private def box27686_12_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram786_left.bind (run row27686Orientation.signs 32 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783857387a1a671867176218490984061a5817321738073a6537653635287a184a184a0849032709830632043a752738173a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_12_gram787_run0 : Option (Grid 12) := box27686_12_gram787_run0Rows.map Grid.ofRows
private theorem box27686_12_gram787_run0_eq : (box27686_12_gram786_left.bind (run row27686Orientation.signs 32 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783857387a1a671867176218490984061a5817321738073a6537653635287a184a184a0849032709830632043a752738173a0738073a0726072a371537170313270)) = box27686_12_gram787_run0 := by decide +kernel

private def box27686_12_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram787_run0.bind (run row27686Orientation.signs 23 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783))).map Grid.toRows)
private def box27686_12_gram787_run32 : Option (Grid 12) := box27686_12_gram787_run32Rows.map Grid.ofRows
private theorem box27686_12_gram787_run32_eq : (box27686_12_gram787_run0.bind (run row27686Orientation.signs 23 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783)) = box27686_12_gram787_run32 := by decide +kernel

private theorem box27686_12_gram787_run : box27686_12_gram786_left.bind (run row27686Orientation.signs 55 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783857387a1a671867176218490984061a5817321738073a6537653635287a184a184a0849032709830632043a752738173a0738073a0726072a371537170313270) = box27686_12_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783857387a1a671867176218490984061a5817321738073a6537653635287a184a184a0849032709830632043a752738173a0738073a0726072a371537170313270 box27686_12_gram787_run0_eq (box27686_12_gram787_run32_eq)

def box27686_12_gram787 : Tree 12 := .close 55 0x8064649396838073637260727062763264a1a68176816081a6719671867196b863a864a5a6858675637561759783857387a1a671867176218490984061a5817321738073a6537653635287a184a184a0849032709830632043a752738173a0738073a0726072a371537170313270
private theorem box27686_12_gram787_checked : box27686_12_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram787_run (by decide +kernel)

private def box27686_12_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram786_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597839672762192a0984086a561a5a974a98397838573a273827321738073a6537653635287a184a140519541503184a0849032709830632052738173a073807350739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram788_run0 : Option (Grid 12) := box27686_12_gram788_run0Rows.map Grid.ofRows
private theorem box27686_12_gram788_run0_eq : (box27686_12_gram786_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597839672762192a0984086a561a5a974a98397838573a273827321738073a6537653635287a184a140519541503184a0849032709830632052738173a073807350739143a0726072a3715371437170313270)) = box27686_12_gram788_run0 := by decide +kernel

private def box27686_12_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram788_run0.bind (run row27686Orientation.signs 15 0x826186b996b896758675617597839672762192a0984086a561a5a974a983))).map Grid.toRows)
private def box27686_12_gram788_run32 : Option (Grid 12) := box27686_12_gram788_run32Rows.map Grid.ofRows
private theorem box27686_12_gram788_run32_eq : (box27686_12_gram788_run0.bind (run row27686Orientation.signs 15 0x826186b996b896758675617597839672762192a0984086a561a5a974a983)) = box27686_12_gram788_run32 := by decide +kernel

private theorem box27686_12_gram788_run : box27686_12_gram786_right.bind (run row27686Orientation.signs 47 0x826186b996b896758675617597839672762192a0984086a561a5a974a98397838573a273827321738073a6537653635287a184a140519541503184a0849032709830632052738173a073807350739143a0726072a3715371437170313270) = box27686_12_gram788_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b896758675617597839672762192a0984086a561a5a974a98397838573a273827321738073a6537653635287a184a140519541503184a0849032709830632052738173a073807350739143a0726072a3715371437170313270 box27686_12_gram788_run0_eq (box27686_12_gram788_run32_eq)

def box27686_12_gram788 : Tree 12 := .close 47 0x826186b996b896758675617597839672762192a0984086a561a5a974a98397838573a273827321738073a6537653635287a184a140519541503184a0849032709830632052738173a073807350739143a0726072a3715371437170313270
private theorem box27686_12_gram788_checked : box27686_12_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram788_run (by decide +kernel)

def box27686_12_gram786 : Tree 12 := .split 6 0x4051507387a175a154a1a471 3 7 (92247434240107) box27686_12_gram787 box27686_12_gram788
private theorem box27686_12_gram786_checked : box27686_12_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram785_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram786_run box27686_12_gram786_left_eq box27686_12_gram786_right_eq box27686_12_gram787_checked box27686_12_gram788_checked

private def box27686_12_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram785_right.bind (run row27686Orientation.signs 12 0x817387a1403184a743a7a273817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram789_run0 : Option (Grid 12) := box27686_12_gram789_run0Rows.map Grid.ofRows
private theorem box27686_12_gram789_run0_eq : (box27686_12_gram785_right.bind (run row27686Orientation.signs 12 0x817387a1403184a743a7a273817387a175a154a1a471a371)) = box27686_12_gram789_run0 := by decide +kernel

private theorem box27686_12_gram789_run : box27686_12_gram785_right.bind (run row27686Orientation.signs 12 0x817387a1403184a743a7a273817387a175a154a1a471a371) = box27686_12_gram789_run0 :=
  box27686_12_gram789_run0_eq

private def box27686_12_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram789_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram789_left : Option (Grid 12) := box27686_12_gram789_leftRows.map Grid.ofRows
private theorem box27686_12_gram789_left_eq : splitChild? row27686Orientation.signs box27686_12_gram789_run0 0 0 3 7 (92247434240107) false = box27686_12_gram789_left := by decide +kernel

private def box27686_12_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram789_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram789_right : Option (Grid 12) := box27686_12_gram789_rightRows.map Grid.ofRows
private theorem box27686_12_gram789_right_eq : splitChild? row27686Orientation.signs box27686_12_gram789_run0 0 0 3 7 (92247434240107) true = box27686_12_gram789_right := by decide +kernel

private def box27686_12_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram789_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a195418541862176218490984061a58273817321738073a65376539143635287a184a1403184a03270632043a752738173a07380736072a371537170313270))).map Grid.toRows)
private def box27686_12_gram790_run0 : Option (Grid 12) := box27686_12_gram790_run0Rows.map Grid.ofRows
private theorem box27686_12_gram790_run0_eq : (box27686_12_gram789_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573975387a195418541862176218490984061a58273817321738073a65376539143635287a184a1403184a03270632043a752738173a07380736072a371537170313270)) = box27686_12_gram790_run0 := by decide +kernel

private def box27686_12_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram790_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978385739753))).map Grid.toRows)
private def box27686_12_gram790_run32 : Option (Grid 12) := box27686_12_gram790_run32Rows.map Grid.ofRows
private theorem box27686_12_gram790_run32_eq : (box27686_12_gram790_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758675978385739753)) = box27686_12_gram790_run32 := by decide +kernel

private theorem box27686_12_gram790_run : box27686_12_gram789_left.bind (run row27686Orientation.signs 40 0x86b996b898b69675867597838573975387a195418541862176218490984061a58273817321738073a65376539143635287a184a1403184a03270632043a752738173a07380736072a371537170313270) = box27686_12_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867597838573975387a195418541862176218490984061a58273817321738073a65376539143635287a184a1403184a03270632043a752738173a07380736072a371537170313270 box27686_12_gram790_run0_eq (box27686_12_gram790_run32_eq)

def box27686_12_gram790 : Tree 12 := .close 40 0x86b996b898b69675867597838573975387a195418541862176218490984061a58273817321738073a65376539143635287a184a1403184a03270632043a752738173a07380736072a371537170313270
private theorem box27686_12_gram790_checked : box27686_12_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram790_run (by decide +kernel)

private def box27686_12_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram789_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5a273817380739753a65376539143635287a140519541503184a032a0632043a732a7a27352738173a073807350739143a072607287a1a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram791_run0 : Option (Grid 12) := box27686_12_gram791_run0Rows.map Grid.ofRows
private theorem box27686_12_gram791_run0_eq : (box27686_12_gram789_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5a273817380739753a65376539143635287a140519541503184a032a0632043a732a7a27352738173a073807350739143a072607287a1a3715371437170313270)) = box27686_12_gram791_run0 := by decide +kernel

private def box27686_12_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram791_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5))).map Grid.toRows)
private def box27686_12_gram791_run32 : Option (Grid 12) := box27686_12_gram791_run32Rows.map Grid.ofRows
private theorem box27686_12_gram791_run32_eq : (box27686_12_gram791_run0.bind (run row27686Orientation.signs 17 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5)) = box27686_12_gram791_run32 := by decide +kernel

private theorem box27686_12_gram791_run : box27686_12_gram789_right.bind (run row27686Orientation.signs 49 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5a273817380739753a65376539143635287a140519541503184a032a0632043a732a7a27352738173a073807350739143a072607287a1a3715371437170313270) = box27686_12_gram791_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5a273817380739753a65376539143635287a140519541503184a032a0632043a732a7a27352738173a073807350739143a072607287a1a3715371437170313270 box27686_12_gram791_run0_eq (box27686_12_gram791_run32_eq)

def box27686_12_gram791 : Tree 12 := .close 49 0x86b996b898b6967586759783857387a1867195418541762184a09840213021a761a5a273817380739753a65376539143635287a140519541503184a032a0632043a732a7a27352738173a073807350739143a072607287a1a3715371437170313270
private theorem box27686_12_gram791_checked : box27686_12_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram791_run (by decide +kernel)

def box27686_12_gram789 : Tree 12 := .split 12 0x817387a1403184a743a7a273817387a175a154a1a471a371 3 7 (92247434240107) box27686_12_gram790 box27686_12_gram791
private theorem box27686_12_gram789_checked : box27686_12_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram785_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram789_run box27686_12_gram789_left_eq box27686_12_gram789_right_eq box27686_12_gram790_checked box27686_12_gram791_checked

def box27686_12_gram785 : Tree 12 := .split 3 0x547176517031 1 10 (101493843031802) box27686_12_gram786 box27686_12_gram789
private theorem box27686_12_gram785_checked : box27686_12_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram779_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram785_run box27686_12_gram785_left_eq box27686_12_gram785_right_eq box27686_12_gram786_checked box27686_12_gram789_checked

def box27686_12_gram779 : Tree 12 := .split 1 0x9230 1 7 (-31696927363953) box27686_12_gram780 box27686_12_gram785
theorem box27686_12_gram779_checked : box27686_12_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram778_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram779_run box27686_12_gram779_left_eq box27686_12_gram779_right_eq box27686_12_gram780_checked box27686_12_gram785_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
