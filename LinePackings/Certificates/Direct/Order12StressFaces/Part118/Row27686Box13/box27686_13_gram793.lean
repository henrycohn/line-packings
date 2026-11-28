module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram792_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_13_gram793_run0 : Option (Grid 12) := box27686_13_gram793_run0Rows.map Grid.ofRows
private theorem box27686_13_gram793_run0_eq : (box27686_13_gram792_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_13_gram793_run0 := by decide +kernel

private theorem box27686_13_gram793_run : box27686_13_gram792_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_13_gram793_run0 :=
  box27686_13_gram793_run0_eq

private def box27686_13_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram793_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram793_left : Option (Grid 12) := box27686_13_gram793_leftRows.map Grid.ofRows
private theorem box27686_13_gram793_left_eq : splitChild? row27686Orientation.signs box27686_13_gram793_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram793_left := by decide +kernel

private def box27686_13_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram793_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram793_right : Option (Grid 12) := box27686_13_gram793_rightRows.map Grid.ofRows
private theorem box27686_13_gram793_right_eq : splitChild? row27686Orientation.signs box27686_13_gram793_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram793_right := by decide +kernel

private def box27686_13_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram793_left.bind (run row27686Orientation.signs 22 0x40319840849381939143437198a084a0a9803270a94084a743a7a974a0738073a07287a1a471a37197317031))).map Grid.toRows)
private def box27686_13_gram794_run0 : Option (Grid 12) := box27686_13_gram794_run0Rows.map Grid.ofRows
private theorem box27686_13_gram794_run0_eq : (box27686_13_gram793_left.bind (run row27686Orientation.signs 22 0x40319840849381939143437198a084a0a9803270a94084a743a7a974a0738073a07287a1a471a37197317031)) = box27686_13_gram794_run0 := by decide +kernel

private theorem box27686_13_gram794_run : box27686_13_gram793_left.bind (run row27686Orientation.signs 22 0x40319840849381939143437198a084a0a9803270a94084a743a7a974a0738073a07287a1a471a37197317031) = box27686_13_gram794_run0 :=
  box27686_13_gram794_run0_eq

private def box27686_13_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram794_run0 0 0 1 10 (101878972027678) false).map Grid.toRows)
private def box27686_13_gram794_left : Option (Grid 12) := box27686_13_gram794_leftRows.map Grid.ofRows
private theorem box27686_13_gram794_left_eq : splitChild? row27686Orientation.signs box27686_13_gram794_run0 0 0 1 10 (101878972027678) false = box27686_13_gram794_left := by decide +kernel

private def box27686_13_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram794_run0 0 0 1 10 (101878972027678) true).map Grid.toRows)
private def box27686_13_gram794_right : Option (Grid 12) := box27686_13_gram794_rightRows.map Grid.ofRows
private theorem box27686_13_gram794_right_eq : splitChild? row27686Orientation.signs box27686_13_gram794_run0 0 0 1 10 (101878972027678) true = box27686_13_gram794_right := by decide +kernel

private def box27686_13_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram794_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1b78184719731903184909840b1849174b7939783b18352738173807387a1b39881935371849098409174a9839783a273a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram795_run0 : Option (Grid 12) := box27686_13_gram795_run0Rows.map Grid.ofRows
private theorem box27686_13_gram795_run0_eq : (box27686_13_gram794_left.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1b78184719731903184909840b1849174b7939783b18352738173807387a1b39881935371849098409174a9839783a273a073807387a175a184a154a1a471a371)) = box27686_13_gram795_run0 := by decide +kernel

private def box27686_13_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram795_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1))).map Grid.toRows)
private def box27686_13_gram795_run32 : Option (Grid 12) := box27686_13_gram795_run32Rows.map Grid.ofRows
private theorem box27686_13_gram795_run32_eq : (box27686_13_gram795_run0.bind (run row27686Orientation.signs 32 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1)) = box27686_13_gram795_run32 := by decide +kernel

private def box27686_13_gram795_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram795_run32.bind (run row27686Orientation.signs 19 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597))).map Grid.toRows)
private def box27686_13_gram795_run64 : Option (Grid 12) := box27686_13_gram795_run64Rows.map Grid.ofRows
private theorem box27686_13_gram795_run64_eq : (box27686_13_gram795_run32.bind (run row27686Orientation.signs 19 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597)) = box27686_13_gram795_run64 := by decide +kernel

private theorem box27686_13_gram795_run : box27686_13_gram794_left.bind (run row27686Orientation.signs 83 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1b78184719731903184909840b1849174b7939783b18352738173807387a1b39881935371849098409174a9839783a273a073807387a175a184a154a1a471a371) = box27686_13_gram795_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1b78184719731903184909840b1849174b7939783b18352738173807387a1b39881935371849098409174a9839783a273a073807387a175a184a154a1a471a371 box27686_13_gram795_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1 box27686_13_gram795_run32_eq (box27686_13_gram795_run64_eq))

def box27686_13_gram795 : Tree 12 := .close 83 0x52b6b253b562b398b597b29752b6b265978387a1b781957195419731873192a09840b198b597b297b18491748193978391838173807387a1b781a081408195718471954197318731903192a084909840b198b197b184a97491748193978391738173807387a1b78184719731903184909840b1849174b7939783b18352738173807387a1b39881935371849098409174a9839783a273a073807387a175a184a154a1a471a371
private theorem box27686_13_gram795_checked : box27686_13_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram794_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram795_run (by decide +kernel)

private def box27686_13_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram794_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471))).map Grid.toRows)
private def box27686_13_gram796_run0 : Option (Grid 12) := box27686_13_gram796_run0Rows.map Grid.ofRows
private theorem box27686_13_gram796_run0_eq : (box27686_13_gram794_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471)) = box27686_13_gram796_run0 := by decide +kernel

private theorem box27686_13_gram796_run : box27686_13_gram794_right.bind (run row27686Orientation.signs 5 0x954187a175a154a1a471) = box27686_13_gram796_run0 :=
  box27686_13_gram796_run0_eq

private def box27686_13_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram796_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram796_left : Option (Grid 12) := box27686_13_gram796_leftRows.map Grid.ofRows
private theorem box27686_13_gram796_left_eq : splitChild? row27686Orientation.signs box27686_13_gram796_run0 0 0 3 7 (92565173774583) false = box27686_13_gram796_left := by decide +kernel

private def box27686_13_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram796_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram796_right : Option (Grid 12) := box27686_13_gram796_rightRows.map Grid.ofRows
private theorem box27686_13_gram796_right_eq : splitChild? row27686Orientation.signs box27686_13_gram796_run0 0 0 3 7 (92565173774583) true = box27686_13_gram796_right := by decide +kernel

private def box27686_13_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram796_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a1967186719571954197317621984061a521738073a65391437692635284a092a03270a940632043a78193a9839783a2735273a0739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram797_run0 : Option (Grid 12) := box27686_13_gram797_run0Rows.map Grid.ofRows
private theorem box27686_13_gram797_run0_eq : (box27686_13_gram796_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a1967186719571954197317621984061a521738073a65391437692635284a092a03270a940632043a78193a9839783a2735273a0739143a0726072a3715371437170313270)) = box27686_13_gram797_run0 := by decide +kernel

private def box27686_13_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram797_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675867563759783857387a196718671))).map Grid.toRows)
private def box27686_13_gram797_run32 : Option (Grid 12) := box27686_13_gram797_run32Rows.map Grid.ofRows
private theorem box27686_13_gram797_run32_eq : (box27686_13_gram797_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675867563759783857387a196718671)) = box27686_13_gram797_run32 := by decide +kernel

private theorem box27686_13_gram797_run : box27686_13_gram796_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b69675867563759783857387a1967186719571954197317621984061a521738073a65391437692635284a092a03270a940632043a78193a9839783a2735273a0739143a0726072a3715371437170313270) = box27686_13_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b69675867563759783857387a1967186719571954197317621984061a521738073a65391437692635284a092a03270a940632043a78193a9839783a2735273a0739143a0726072a3715371437170313270 box27686_13_gram797_run0_eq (box27686_13_gram797_run32_eq)

def box27686_13_gram797 : Tree 12 := .close 44 0x63b996b8b39898b69675867563759783857387a1967186719571954197317621984061a521738073a65391437692635284a092a03270a940632043a78193a9839783a2735273a0739143a0726072a3715371437170313270
private theorem box27686_13_gram797_checked : box27686_13_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram797_run (by decide +kernel)

private def box27686_13_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram796_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672635287a1637063205273217397539143769296729541403184a092a03270a94043a784938193a9839783a273a073807397539143a0726072a371537143717031))).map Grid.toRows)
private def box27686_13_gram798_run0 : Option (Grid 12) := box27686_13_gram798_run0Rows.map Grid.ofRows
private theorem box27686_13_gram798_run0_eq : (box27686_13_gram796_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672635287a1637063205273217397539143769296729541403184a092a03270a94043a784938193a9839783a273a073807397539143a0726072a371537143717031)) = box27686_13_gram798_run0 := by decide +kernel

private def box27686_13_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram798_run0.bind (run row27686Orientation.signs 19 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672))).map Grid.toRows)
private def box27686_13_gram798_run32 : Option (Grid 12) := box27686_13_gram798_run32Rows.map Grid.ofRows
private theorem box27686_13_gram798_run32_eq : (box27686_13_gram798_run0.bind (run row27686Orientation.signs 19 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672)) = box27686_13_gram798_run32 := by decide +kernel

private theorem box27686_13_gram798_run : box27686_13_gram796_right.bind (run row27686Orientation.signs 51 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672635287a1637063205273217397539143769296729541403184a092a03270a94043a784938193a9839783a273a073807397539143a0726072a371537143717031) = box27686_13_gram798_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672635287a1637063205273217397539143769296729541403184a092a03270a94043a784938193a9839783a273a073807397539143a0726072a371537143717031 box27686_13_gram798_run0_eq (box27686_13_gram798_run32_eq)

def box27686_13_gram798 : Tree 12 := .close 51 0x86b996b898b696758675975386719571857195417621984061a5978385738073a65376929672635287a1637063205273217397539143769296729541403184a092a03270a94043a784938193a9839783a273a073807397539143a0726072a371537143717031
private theorem box27686_13_gram798_checked : box27686_13_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram798_run (by decide +kernel)

def box27686_13_gram796 : Tree 12 := .split 5 0x954187a175a154a1a471 3 7 (92565173774583) box27686_13_gram797 box27686_13_gram798
private theorem box27686_13_gram796_checked : box27686_13_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram794_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram796_run box27686_13_gram796_left_eq box27686_13_gram796_right_eq box27686_13_gram797_checked box27686_13_gram798_checked

def box27686_13_gram794 : Tree 12 := .split 22 0x40319840849381939143437198a084a0a9803270a94084a743a7a974a0738073a07287a1a471a37197317031 1 10 (101878972027678) box27686_13_gram795 box27686_13_gram796
private theorem box27686_13_gram794_checked : box27686_13_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram793_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram794_run box27686_13_gram794_left_eq box27686_13_gram794_right_eq box27686_13_gram795_checked box27686_13_gram796_checked

private def box27686_13_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram793_right.bind (run row27686Orientation.signs 2 0x76517031))).map Grid.toRows)
private def box27686_13_gram799_run0 : Option (Grid 12) := box27686_13_gram799_run0Rows.map Grid.ofRows
private theorem box27686_13_gram799_run0_eq : (box27686_13_gram793_right.bind (run row27686Orientation.signs 2 0x76517031)) = box27686_13_gram799_run0 := by decide +kernel

private theorem box27686_13_gram799_run : box27686_13_gram793_right.bind (run row27686Orientation.signs 2 0x76517031) = box27686_13_gram799_run0 :=
  box27686_13_gram799_run0_eq

private def box27686_13_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram799_run0 0 0 1 10 (101878972027678) false).map Grid.toRows)
private def box27686_13_gram799_left : Option (Grid 12) := box27686_13_gram799_leftRows.map Grid.ofRows
private theorem box27686_13_gram799_left_eq : splitChild? row27686Orientation.signs box27686_13_gram799_run0 0 0 1 10 (101878972027678) false = box27686_13_gram799_left := by decide +kernel

private def box27686_13_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram799_run0 0 0 1 10 (101878972027678) true).map Grid.toRows)
private def box27686_13_gram799_right : Option (Grid 12) := box27686_13_gram799_rightRows.map Grid.ofRows
private theorem box27686_13_gram799_right_eq : splitChild? row27686Orientation.signs box27686_13_gram799_run0 0 0 1 10 (101878972027678) true = box27686_13_gram799_right := by decide +kernel

private def box27686_13_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram799_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471))).map Grid.toRows)
private def box27686_13_gram800_run0 : Option (Grid 12) := box27686_13_gram800_run0Rows.map Grid.ofRows
private theorem box27686_13_gram800_run0_eq : (box27686_13_gram799_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471)) = box27686_13_gram800_run0 := by decide +kernel

private theorem box27686_13_gram800_run : box27686_13_gram799_left.bind (run row27686Orientation.signs 6 0x4051507387a175a154a1a471) = box27686_13_gram800_run0 :=
  box27686_13_gram800_run0_eq

private def box27686_13_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram800_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram800_left : Option (Grid 12) := box27686_13_gram800_leftRows.map Grid.ofRows
private theorem box27686_13_gram800_left_eq : splitChild? row27686Orientation.signs box27686_13_gram800_run0 0 0 3 7 (92565173774583) false = box27686_13_gram800_left := by decide +kernel

private def box27686_13_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram800_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram800_right : Option (Grid 12) := box27686_13_gram800_rightRows.map Grid.ofRows
private theorem box27686_13_gram800_right_eq : splitChild? row27686Orientation.signs box27686_13_gram800_run0 0 0 3 7 (92565173774583) true = box27686_13_gram800_right := by decide +kernel

private def box27686_13_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram800_left.bind (run row27686Orientation.signs 27 0x5286857685738273768186717621617587a1762161a5527381732173a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_13_gram801_run0 : Option (Grid 12) := box27686_13_gram801_run0Rows.map Grid.ofRows
private theorem box27686_13_gram801_run0_eq : (box27686_13_gram800_left.bind (run row27686Orientation.signs 27 0x5286857685738273768186717621617587a1762161a5527381732173a6537653635287a132706320527381736072a371537170313270)) = box27686_13_gram801_run0 := by decide +kernel

private theorem box27686_13_gram801_run : box27686_13_gram800_left.bind (run row27686Orientation.signs 27 0x5286857685738273768186717621617587a1762161a5527381732173a6537653635287a132706320527381736072a371537170313270) = box27686_13_gram801_run0 :=
  box27686_13_gram801_run0_eq

def box27686_13_gram801 : Tree 12 := .close 27 0x5286857685738273768186717621617587a1762161a5527381732173a6537653635287a132706320527381736072a371537170313270
private theorem box27686_13_gram801_checked : box27686_13_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram801_run (by decide +kernel)

private def box27686_13_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram800_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617597838573967286719541762192a0984061a5a974a9839783a27321738073a65376539143635287a184a14051503184a0849032709830632043a752738173a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_13_gram802_run0 : Option (Grid 12) := box27686_13_gram802_run0Rows.map Grid.ofRows
private theorem box27686_13_gram802_run0_eq : (box27686_13_gram800_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617597838573967286719541762192a0984061a5a974a9839783a27321738073a65376539143635287a184a14051503184a0849032709830632043a752738173a0738073a0726072a371537170313270)) = box27686_13_gram802_run0 := by decide +kernel

private def box27686_13_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram802_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b896758675617597838573967286719541762192a0))).map Grid.toRows)
private def box27686_13_gram802_run32 : Option (Grid 12) := box27686_13_gram802_run32Rows.map Grid.ofRows
private theorem box27686_13_gram802_run32_eq : (box27686_13_gram802_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b896758675617597838573967286719541762192a0)) = box27686_13_gram802_run32 := by decide +kernel

private theorem box27686_13_gram802_run : box27686_13_gram800_right.bind (run row27686Orientation.signs 47 0x70627681608186b996b896758675617597838573967286719541762192a0984061a5a974a9839783a27321738073a65376539143635287a184a14051503184a0849032709830632043a752738173a0738073a0726072a371537170313270) = box27686_13_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b896758675617597838573967286719541762192a0984061a5a974a9839783a27321738073a65376539143635287a184a14051503184a0849032709830632043a752738173a0738073a0726072a371537170313270 box27686_13_gram802_run0_eq (box27686_13_gram802_run32_eq)

def box27686_13_gram802 : Tree 12 := .close 47 0x70627681608186b996b896758675617597838573967286719541762192a0984061a5a974a9839783a27321738073a65376539143635287a184a14051503184a0849032709830632043a752738173a0738073a0726072a371537170313270
private theorem box27686_13_gram802_checked : box27686_13_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram802_run (by decide +kernel)

def box27686_13_gram800 : Tree 12 := .split 6 0x4051507387a175a154a1a471 3 7 (92565173774583) box27686_13_gram801 box27686_13_gram802
private theorem box27686_13_gram800_checked : box27686_13_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram800_run box27686_13_gram800_left_eq box27686_13_gram800_right_eq box27686_13_gram801_checked box27686_13_gram802_checked

private def box27686_13_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram799_right.bind (run row27686Orientation.signs 15 0x40519541503191438471537143a7a2738173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram803_run0 : Option (Grid 12) := box27686_13_gram803_run0Rows.map Grid.ofRows
private theorem box27686_13_gram803_run0_eq : (box27686_13_gram799_right.bind (run row27686Orientation.signs 15 0x40519541503191438471537143a7a2738173507387a175a154a1a471a371)) = box27686_13_gram803_run0 := by decide +kernel

private theorem box27686_13_gram803_run : box27686_13_gram799_right.bind (run row27686Orientation.signs 15 0x40519541503191438471537143a7a2738173507387a175a154a1a471a371) = box27686_13_gram803_run0 :=
  box27686_13_gram803_run0_eq

private def box27686_13_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram803_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram803_left : Option (Grid 12) := box27686_13_gram803_leftRows.map Grid.ofRows
private theorem box27686_13_gram803_left_eq : splitChild? row27686Orientation.signs box27686_13_gram803_run0 0 0 3 7 (92565173774583) false = box27686_13_gram803_left := by decide +kernel

private def box27686_13_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram803_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram803_right : Option (Grid 12) := box27686_13_gram803_rightRows.map Grid.ofRows
private theorem box27686_13_gram803_right_eq : splitChild? row27686Orientation.signs box27686_13_gram803_run0 0 0 3 7 (92565173774583) true = box27686_13_gram803_right := by decide +kernel

private def box27686_13_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram803_left.bind (run row27686Orientation.signs 32 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541854176218490984061a5817321738073a65376539143635287a184a1403184a032a0632043a7a27352738173a07380739753a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_13_gram804_run0 : Option (Grid 12) := box27686_13_gram804_run0Rows.map Grid.ofRows
private theorem box27686_13_gram804_run0_eq : (box27686_13_gram803_left.bind (run row27686Orientation.signs 32 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541854176218490984061a5817321738073a65376539143635287a184a1403184a032a0632043a7a27352738173a07380739753a072607287a1a371537170313270)) = box27686_13_gram804_run0 := by decide +kernel

private def box27686_13_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram804_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541))).map Grid.toRows)
private def box27686_13_gram804_run32 : Option (Grid 12) := box27686_13_gram804_run32Rows.map Grid.ofRows
private theorem box27686_13_gram804_run32_eq : (box27686_13_gram804_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541)) = box27686_13_gram804_run32 := by decide +kernel

private theorem box27686_13_gram804_run : box27686_13_gram803_left.bind (run row27686Orientation.signs 52 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541854176218490984061a5817321738073a65376539143635287a184a1403184a032a0632043a7a27352738173a07380739753a072607287a1a371537170313270) = box27686_13_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541854176218490984061a5817321738073a65376539143635287a184a1403184a032a0632043a7a27352738173a07380739753a072607287a1a371537170313270 box27686_13_gram804_run0_eq (box27686_13_gram804_run32_eq)

def box27686_13_gram804 : Tree 12 := .close 52 0x6490648086b996b860a898b664a5a68596758675978385738073607287a1a6719671867164719541854176218490984061a5817321738073a65376539143635287a184a1403184a032a0632043a7a27352738173a07380739753a072607287a1a371537170313270
private theorem box27686_13_gram804_checked : box27686_13_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram804_run (by decide +kernel)

private def box27686_13_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram803_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a084909840213021a761a5a273817380739753a65376539143635287a14051503184a032a0632043a732a7a27352738173a0738073a072607287a1a371537170313270))).map Grid.toRows)
private def box27686_13_gram805_run0 : Option (Grid 12) := box27686_13_gram805_run0Rows.map Grid.ofRows
private theorem box27686_13_gram805_run0_eq : (box27686_13_gram803_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a084909840213021a761a5a273817380739753a65376539143635287a14051503184a032a0632043a732a7a27352738173a0738073a072607287a1a371537170313270)) = box27686_13_gram805_run0 := by decide +kernel

private def box27686_13_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram805_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a08490))).map Grid.toRows)
private def box27686_13_gram805_run32 : Option (Grid 12) := box27686_13_gram805_run32Rows.map Grid.ofRows
private theorem box27686_13_gram805_run32_eq : (box27686_13_gram805_run0.bind (run row27686Orientation.signs 20 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a08490)) = box27686_13_gram805_run32 := by decide +kernel

private theorem box27686_13_gram805_run : box27686_13_gram803_right.bind (run row27686Orientation.signs 52 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a084909840213021a761a5a273817380739753a65376539143635287a14051503184a032a0632043a732a7a27352738173a0738073a072607287a1a371537170313270) = box27686_13_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a084909840213021a761a5a273817380739753a65376539143635287a14051503184a032a0632043a732a7a27352738173a0738073a072607287a1a371537170313270 box27686_13_gram805_run0_eq (box27686_13_gram805_run32_eq)

def box27686_13_gram805 : Tree 12 := .close 52 0x6490648086b996b898b664a59675867597838573607287a1a6718671647195418541762184a084909840213021a761a5a273817380739753a65376539143635287a14051503184a032a0632043a732a7a27352738173a0738073a072607287a1a371537170313270
private theorem box27686_13_gram805_checked : box27686_13_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram805_run (by decide +kernel)

def box27686_13_gram803 : Tree 12 := .split 15 0x40519541503191438471537143a7a2738173507387a175a154a1a471a371 3 7 (92565173774583) box27686_13_gram804 box27686_13_gram805
private theorem box27686_13_gram803_checked : box27686_13_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram803_run box27686_13_gram803_left_eq box27686_13_gram803_right_eq box27686_13_gram804_checked box27686_13_gram805_checked

def box27686_13_gram799 : Tree 12 := .split 2 0x76517031 1 10 (101878972027678) box27686_13_gram800 box27686_13_gram803
private theorem box27686_13_gram799_checked : box27686_13_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram793_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram799_run box27686_13_gram799_left_eq box27686_13_gram799_right_eq box27686_13_gram800_checked box27686_13_gram803_checked

def box27686_13_gram793 : Tree 12 := .split 1 0x9230 1 7 (-32215663721436) box27686_13_gram794 box27686_13_gram799
theorem box27686_13_gram793_checked : box27686_13_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram793_run box27686_13_gram793_left_eq box27686_13_gram793_right_eq box27686_13_gram794_checked box27686_13_gram799_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
