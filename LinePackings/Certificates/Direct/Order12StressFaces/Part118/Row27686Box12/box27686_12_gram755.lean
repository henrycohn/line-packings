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
private def box27686_12_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram754_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_12_gram755_run0 : Option (Grid 12) := box27686_12_gram755_run0Rows.map Grid.ofRows
private theorem box27686_12_gram755_run0_eq : (box27686_12_gram754_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_12_gram755_run0 := by decide +kernel

private theorem box27686_12_gram755_run : box27686_12_gram754_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_12_gram755_run0 :=
  box27686_12_gram755_run0_eq

private def box27686_12_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram755_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram755_left : Option (Grid 12) := box27686_12_gram755_leftRows.map Grid.ofRows
private theorem box27686_12_gram755_left_eq : splitChild? row27686Orientation.signs box27686_12_gram755_run0 0 0 3 7 (98244370150290) false = box27686_12_gram755_left := by decide +kernel

private def box27686_12_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram755_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram755_right : Option (Grid 12) := box27686_12_gram755_rightRows.map Grid.ofRows
private theorem box27686_12_gram755_right_eq : splitChild? row27686Orientation.signs box27686_12_gram755_run0 0 0 3 7 (98244370150290) true = box27686_12_gram755_right := by decide +kernel

private def box27686_12_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram755_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_12_gram756_run0 : Option (Grid 12) := box27686_12_gram756_run0Rows.map Grid.ofRows
private theorem box27686_12_gram756_run0_eq : (box27686_12_gram755_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_12_gram756_run0 := by decide +kernel

private theorem box27686_12_gram756_run : box27686_12_gram755_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_12_gram756_run0 :=
  box27686_12_gram756_run0_eq

private def box27686_12_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram756_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram756_left : Option (Grid 12) := box27686_12_gram756_leftRows.map Grid.ofRows
private theorem box27686_12_gram756_left_eq : splitChild? row27686Orientation.signs box27686_12_gram756_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram756_left := by decide +kernel

private def box27686_12_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram756_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram756_right : Option (Grid 12) := box27686_12_gram756_rightRows.map Grid.ofRows
private theorem box27686_12_gram756_right_eq : splitChild? row27686Orientation.signs box27686_12_gram756_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram756_right := by decide +kernel

private def box27686_12_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram756_left.bind (run row27686Orientation.signs 32 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783918391738173807387a19840917481939783a27381739843914387a184a14371403184a084903270983043a784a591742173a0738073a4715471a37143717031))).map Grid.toRows)
private def box27686_12_gram757_run0 : Option (Grid 12) := box27686_12_gram757_run0Rows.map Grid.ofRows
private theorem box27686_12_gram757_run0_eq : (box27686_12_gram756_left.bind (run row27686Orientation.signs 32 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783918391738173807387a19840917481939783a27381739843914387a184a14371403184a084903270983043a784a591742173a0738073a4715471a37143717031)) = box27686_12_gram757_run0 := by decide +kernel

private def box27686_12_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram757_run0.bind (run row27686Orientation.signs 32 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783))).map Grid.toRows)
private def box27686_12_gram757_run32 : Option (Grid 12) := box27686_12_gram757_run32Rows.map Grid.ofRows
private theorem box27686_12_gram757_run32_eq : (box27686_12_gram757_run0.bind (run row27686Orientation.signs 32 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783)) = box27686_12_gram757_run32 := by decide +kernel

private def box27686_12_gram757_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram757_run32.bind (run row27686Orientation.signs 19 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173))).map Grid.toRows)
private def box27686_12_gram757_run64 : Option (Grid 12) := box27686_12_gram757_run64Rows.map Grid.ofRows
private theorem box27686_12_gram757_run64_eq : (box27686_12_gram757_run32.bind (run row27686Orientation.signs 19 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173)) = box27686_12_gram757_run64 := by decide +kernel

private theorem box27686_12_gram757_run : box27686_12_gram756_left.bind (run row27686Orientation.signs 83 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783918391738173807387a19840917481939783a27381739843914387a184a14371403184a084903270983043a784a591742173a0738073a4715471a37143717031) = box27686_12_gram757_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783918391738173807387a19840917481939783a27381739843914387a184a14371403184a084903270983043a784a591742173a0738073a4715471a37143717031 box27686_12_gram757_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783 box27686_12_gram757_run32_eq (box27686_12_gram757_run64_eq))

def box27686_12_gram757 : Tree 12 := .close 83 0xb072b781b28170818271874184909840b198b098b297b1977194917481939783918382738173807387a1b781408187419731903192a084909840b184a97491748193b7839783b1839183b0838173807387a1a08140818471873190318490b398917481939783918391738173807387a19840917481939783a27381739843914387a184a14371403184a084903270983043a784a591742173a0738073a4715471a37143717031
private theorem box27686_12_gram757_checked : box27686_12_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram756_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram757_run (by decide +kernel)

private def box27686_12_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram756_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram758_run0 : Option (Grid 12) := box27686_12_gram758_run0Rows.map Grid.ofRows
private theorem box27686_12_gram758_run0_eq : (box27686_12_gram756_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram758_run0 := by decide +kernel

private theorem box27686_12_gram758_run : box27686_12_gram756_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram758_run0 :=
  box27686_12_gram758_run0_eq

private def box27686_12_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram758_run0 0 0 1 10 (78228204475852) false).map Grid.toRows)
private def box27686_12_gram758_left : Option (Grid 12) := box27686_12_gram758_leftRows.map Grid.ofRows
private theorem box27686_12_gram758_left_eq : splitChild? row27686Orientation.signs box27686_12_gram758_run0 0 0 1 10 (78228204475852) false = box27686_12_gram758_left := by decide +kernel

private def box27686_12_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram758_run0 0 0 1 10 (78228204475852) true).map Grid.toRows)
private def box27686_12_gram758_right : Option (Grid 12) := box27686_12_gram758_rightRows.map Grid.ofRows
private theorem box27686_12_gram758_right_eq : splitChild? row27686Orientation.signs box27686_12_gram758_run0 0 0 1 10 (78228204475852) true = box27686_12_gram758_right := by decide +kernel

private def box27686_12_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram758_left.bind (run row27686Orientation.signs 13 0x765340516320607287a150a181735073a07287a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram759_run0 : Option (Grid 12) := box27686_12_gram759_run0Rows.map Grid.ofRows
private theorem box27686_12_gram759_run0_eq : (box27686_12_gram758_left.bind (run row27686Orientation.signs 13 0x765340516320607287a150a181735073a07287a175a154a1a471)) = box27686_12_gram759_run0 := by decide +kernel

private theorem box27686_12_gram759_run : box27686_12_gram758_left.bind (run row27686Orientation.signs 13 0x765340516320607287a150a181735073a07287a175a154a1a471) = box27686_12_gram759_run0 :=
  box27686_12_gram759_run0_eq

private def box27686_12_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram759_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram759_left : Option (Grid 12) := box27686_12_gram759_leftRows.map Grid.ofRows
private theorem box27686_12_gram759_left_eq : splitChild? row27686Orientation.signs box27686_12_gram759_run0 0 0 3 7 (92247434240107) false = box27686_12_gram759_left := by decide +kernel

private def box27686_12_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram759_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram759_right : Option (Grid 12) := box27686_12_gram759_rightRows.map Grid.ofRows
private theorem box27686_12_gram759_right_eq : splitChild? row27686Orientation.signs box27686_12_gram759_run0 0 0 3 7 (92247434240107) true = box27686_12_gram759_right := by decide +kernel

private def box27686_12_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram759_left.bind (run row27686Orientation.signs 27 0x7652753276815286867561758265763263a886a5a68585738273a6537653635287a185a185713270632052738173a371537170313270))).map Grid.toRows)
private def box27686_12_gram760_run0 : Option (Grid 12) := box27686_12_gram760_run0Rows.map Grid.ofRows
private theorem box27686_12_gram760_run0_eq : (box27686_12_gram759_left.bind (run row27686Orientation.signs 27 0x7652753276815286867561758265763263a886a5a68585738273a6537653635287a185a185713270632052738173a371537170313270)) = box27686_12_gram760_run0 := by decide +kernel

private theorem box27686_12_gram760_run : box27686_12_gram759_left.bind (run row27686Orientation.signs 27 0x7652753276815286867561758265763263a886a5a68585738273a6537653635287a185a185713270632052738173a371537170313270) = box27686_12_gram760_run0 :=
  box27686_12_gram760_run0_eq

def box27686_12_gram760 : Tree 12 := .close 27 0x7652753276815286867561758265763263a886a5a68585738273a6537653635287a185a185713270632052738173a371537170313270
private theorem box27686_12_gram760_checked : box27686_12_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram760_run (by decide +kernel)

private def box27686_12_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram759_right.bind (run row27686Orientation.signs 32 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1867185717621983061a55273817321738073a65376539143635287a14051503184a084903270632043a752738173a073807350736072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram761_run0 : Option (Grid 12) := box27686_12_gram761_run0Rows.map Grid.ofRows
private theorem box27686_12_gram761_run0_eq : (box27686_12_gram759_right.bind (run row27686Orientation.signs 32 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1867185717621983061a55273817321738073a65376539143635287a14051503184a084903270632043a752738173a073807350736072a3715371437170313270)) = box27686_12_gram761_run0 := by decide +kernel

private def box27686_12_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram761_run0.bind (run row27686Orientation.signs 22 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1))).map Grid.toRows)
private def box27686_12_gram761_run32 : Option (Grid 12) := box27686_12_gram761_run32Rows.map Grid.ofRows
private theorem box27686_12_gram761_run32_eq : (box27686_12_gram761_run0.bind (run row27686Orientation.signs 22 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1)) = box27686_12_gram761_run32 := by decide +kernel

private theorem box27686_12_gram761_run : box27686_12_gram759_right.bind (run row27686Orientation.signs 54 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1867185717621983061a55273817321738073a65376539143635287a14051503184a084903270632043a752738173a073807350736072a3715371437170313270) = box27686_12_gram761_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1867185717621983061a55273817321738073a65376539143635287a14051503184a084903270632043a752738173a073807350736072a3715371437170313270 box27686_12_gram761_run0_eq (box27686_12_gram761_run32_eq)

def box27686_12_gram761 : Tree 12 := .close 54 0x409898b696759783763284a1867163719541762196b863a8a68586756175918385738173a653635287a185a1867185717621983061a55273817321738073a65376539143635287a14051503184a084903270632043a752738173a073807350736072a3715371437170313270
private theorem box27686_12_gram761_checked : box27686_12_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram759_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram761_run (by decide +kernel)

def box27686_12_gram759 : Tree 12 := .split 13 0x765340516320607287a150a181735073a07287a175a154a1a471 3 7 (92247434240107) box27686_12_gram760 box27686_12_gram761
private theorem box27686_12_gram759_checked : box27686_12_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram759_run box27686_12_gram759_left_eq box27686_12_gram759_right_eq box27686_12_gram760_checked box27686_12_gram761_checked

private def box27686_12_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram758_right.bind (run row27686Orientation.signs 7 0x765387a163208173607287a175a1))).map Grid.toRows)
private def box27686_12_gram762_run0 : Option (Grid 12) := box27686_12_gram762_run0Rows.map Grid.ofRows
private theorem box27686_12_gram762_run0_eq : (box27686_12_gram758_right.bind (run row27686Orientation.signs 7 0x765387a163208173607287a175a1)) = box27686_12_gram762_run0 := by decide +kernel

private theorem box27686_12_gram762_run : box27686_12_gram758_right.bind (run row27686Orientation.signs 7 0x765387a163208173607287a175a1) = box27686_12_gram762_run0 :=
  box27686_12_gram762_run0_eq

private def box27686_12_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram762_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram762_left : Option (Grid 12) := box27686_12_gram762_leftRows.map Grid.ofRows
private theorem box27686_12_gram762_left_eq : splitChild? row27686Orientation.signs box27686_12_gram762_run0 0 0 3 7 (92247434240107) false = box27686_12_gram762_left := by decide +kernel

private def box27686_12_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram762_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram762_right : Option (Grid 12) := box27686_12_gram762_rightRows.map Grid.ofRows
private theorem box27686_12_gram762_right_eq : splitChild? row27686Orientation.signs box27686_12_gram762_run0 0 0 3 7 (92247434240107) true = box27686_12_gram762_right := by decide +kernel

private def box27686_12_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram762_left.bind (run row27686Orientation.signs 32 0x7063637260727062763276816081637163a86187a685617585738173807387a18671a621762161a5a27381732173a6537653635287a13270632052738173a371537170313270))).map Grid.toRows)
private def box27686_12_gram763_run0 : Option (Grid 12) := box27686_12_gram763_run0Rows.map Grid.ofRows
private theorem box27686_12_gram763_run0_eq : (box27686_12_gram762_left.bind (run row27686Orientation.signs 32 0x7063637260727062763276816081637163a86187a685617585738173807387a18671a621762161a5a27381732173a6537653635287a13270632052738173a371537170313270)) = box27686_12_gram763_run0 := by decide +kernel

private def box27686_12_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram763_run0.bind (run row27686Orientation.signs 3 0x706363726072))).map Grid.toRows)
private def box27686_12_gram763_run32 : Option (Grid 12) := box27686_12_gram763_run32Rows.map Grid.ofRows
private theorem box27686_12_gram763_run32_eq : (box27686_12_gram763_run0.bind (run row27686Orientation.signs 3 0x706363726072)) = box27686_12_gram763_run32 := by decide +kernel

private theorem box27686_12_gram763_run : box27686_12_gram762_left.bind (run row27686Orientation.signs 35 0x7063637260727062763276816081637163a86187a685617585738173807387a18671a621762161a5a27381732173a6537653635287a13270632052738173a371537170313270) = box27686_12_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x7063637260727062763276816081637163a86187a685617585738173807387a18671a621762161a5a27381732173a6537653635287a13270632052738173a371537170313270 box27686_12_gram763_run0_eq (box27686_12_gram763_run32_eq)

def box27686_12_gram763 : Tree 12 := .close 35 0x7063637260727062763276816081637163a86187a685617585738173807387a18671a621762161a5a27381732173a6537653635287a13270632052738173a371537170313270
private theorem box27686_12_gram763_checked : box27686_12_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram762_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram763_run (by decide +kernel)

private def box27686_12_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram762_right.bind (run row27686Orientation.signs 30 0x98b696718671762196b8867561759783857387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_12_gram764_run0 : Option (Grid 12) := box27686_12_gram764_run0Rows.map Grid.ofRows
private theorem box27686_12_gram764_run0_eq : (box27686_12_gram762_right.bind (run row27686Orientation.signs 30 0x98b696718671762196b8867561759783857387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270)) = box27686_12_gram764_run0 := by decide +kernel

private theorem box27686_12_gram764_run : box27686_12_gram762_right.bind (run row27686Orientation.signs 30 0x98b696718671762196b8867561759783857387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270) = box27686_12_gram764_run0 :=
  box27686_12_gram764_run0_eq

def box27686_12_gram764 : Tree 12 := .close 30 0x98b696718671762196b8867561759783857387a186717621983061a5817321738073a6537653635287a132706320527381736072a371537170313270
private theorem box27686_12_gram764_checked : box27686_12_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram762_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram764_run (by decide +kernel)

def box27686_12_gram762 : Tree 12 := .split 7 0x765387a163208173607287a175a1 3 7 (92247434240107) box27686_12_gram763 box27686_12_gram764
private theorem box27686_12_gram762_checked : box27686_12_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram758_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram762_run box27686_12_gram762_left_eq box27686_12_gram762_right_eq box27686_12_gram763_checked box27686_12_gram764_checked

def box27686_12_gram758 : Tree 12 := .split 1 0x7031 1 10 (78228204475852) box27686_12_gram759 box27686_12_gram762
private theorem box27686_12_gram758_checked : box27686_12_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram756_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram758_run box27686_12_gram758_left_eq box27686_12_gram758_right_eq box27686_12_gram759_checked box27686_12_gram762_checked

def box27686_12_gram756 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-31696927363953) box27686_12_gram757 box27686_12_gram758
private theorem box27686_12_gram756_checked : box27686_12_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram755_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram756_run box27686_12_gram756_left_eq box27686_12_gram756_right_eq box27686_12_gram757_checked box27686_12_gram758_checked

private def box27686_12_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram755_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_12_gram765_run0 : Option (Grid 12) := box27686_12_gram765_run0Rows.map Grid.ofRows
private theorem box27686_12_gram765_run0_eq : (box27686_12_gram755_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_12_gram765_run0 := by decide +kernel

private theorem box27686_12_gram765_run : box27686_12_gram755_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_12_gram765_run0 :=
  box27686_12_gram765_run0_eq

private def box27686_12_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram765_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram765_left : Option (Grid 12) := box27686_12_gram765_leftRows.map Grid.ofRows
private theorem box27686_12_gram765_left_eq : splitChild? row27686Orientation.signs box27686_12_gram765_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram765_left := by decide +kernel

private def box27686_12_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram765_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram765_right : Option (Grid 12) := box27686_12_gram765_rightRows.map Grid.ofRows
private theorem box27686_12_gram765_right_eq : splitChild? row27686Orientation.signs box27686_12_gram765_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram765_right := by decide +kernel

private def box27686_12_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram765_left.bind (run row27686Orientation.signs 32 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b0988193b0838173a2719840b39891749783217380739843914387a184a14081437184a084903270983043a784a5a2738173a073807387a175a1a4715471a3717031))).map Grid.toRows)
private def box27686_12_gram766_run0 : Option (Grid 12) := box27686_12_gram766_run0Rows.map Grid.ofRows
private theorem box27686_12_gram766_run0_eq : (box27686_12_gram765_left.bind (run row27686Orientation.signs 32 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b0988193b0838173a2719840b39891749783217380739843914387a184a14081437184a084903270983043a784a5a2738173a073807387a175a1a4715471a3717031)) = box27686_12_gram766_run0 := by decide +kernel

private def box27686_12_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram766_run0.bind (run row27686Orientation.signs 32 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b098))).map Grid.toRows)
private def box27686_12_gram766_run32 : Option (Grid 12) := box27686_12_gram766_run32Rows.map Grid.ofRows
private theorem box27686_12_gram766_run32_eq : (box27686_12_gram766_run0.bind (run row27686Orientation.signs 32 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b098)) = box27686_12_gram766_run32 := by decide +kernel

private def box27686_12_gram766_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram766_run32.bind (run row27686Orientation.signs 25 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1))).map Grid.toRows)
private def box27686_12_gram766_run64 : Option (Grid 12) := box27686_12_gram766_run64Rows.map Grid.ofRows
private theorem box27686_12_gram766_run64_eq : (box27686_12_gram766_run32.bind (run row27686Orientation.signs 25 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1)) = box27686_12_gram766_run64 := by decide +kernel

private theorem box27686_12_gram766_run : box27686_12_gram765_left.bind (run row27686Orientation.signs 89 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b0988193b0838173a2719840b39891749783217380739843914387a184a14081437184a084903270983043a784a5a2738173a073807387a175a1a4715471a3717031) = box27686_12_gram766_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b0988193b0838173a2719840b39891749783217380739843914387a184a14081437184a084903270983043a784a5a2738173a073807387a175a1a4715471a3717031 box27686_12_gram766_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b098 box27686_12_gram766_run32_eq (box27686_12_gram766_run64_eq))

def box27686_12_gram766 : Tree 12 := .close 89 0x807470b2b792b07287a1b781b281408192a08490a980b198b09882a7b297b197a087917481939783918382738173807387a1b78197418741903192a08490a9809840b198b197b785a9749174b7939783b18391838173807387a1b781a0814081857184718541973187318490b180b398b0988193b0838173a2719840b39891749783217380739843914387a184a14081437184a084903270983043a784a5a2738173a073807387a175a1a4715471a3717031
private theorem box27686_12_gram766_checked : box27686_12_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram766_run (by decide +kernel)

private def box27686_12_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram765_right.bind (run row27686Orientation.signs 4 0x3270914343717031))).map Grid.toRows)
private def box27686_12_gram767_run0 : Option (Grid 12) := box27686_12_gram767_run0Rows.map Grid.ofRows
private theorem box27686_12_gram767_run0_eq : (box27686_12_gram765_right.bind (run row27686Orientation.signs 4 0x3270914343717031)) = box27686_12_gram767_run0 := by decide +kernel

private theorem box27686_12_gram767_run : box27686_12_gram765_right.bind (run row27686Orientation.signs 4 0x3270914343717031) = box27686_12_gram767_run0 :=
  box27686_12_gram767_run0_eq

private def box27686_12_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram767_run0 0 0 1 10 (78228204475852) false).map Grid.toRows)
private def box27686_12_gram767_left : Option (Grid 12) := box27686_12_gram767_leftRows.map Grid.ofRows
private theorem box27686_12_gram767_left_eq : splitChild? row27686Orientation.signs box27686_12_gram767_run0 0 0 1 10 (78228204475852) false = box27686_12_gram767_left := by decide +kernel

private def box27686_12_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram767_run0 0 0 1 10 (78228204475852) true).map Grid.toRows)
private def box27686_12_gram767_right : Option (Grid 12) := box27686_12_gram767_rightRows.map Grid.ofRows
private theorem box27686_12_gram767_right_eq : splitChild? row27686Orientation.signs box27686_12_gram767_run0 0 0 1 10 (78228204475852) true = box27686_12_gram767_right := by decide +kernel

private def box27686_12_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram767_left.bind (run row27686Orientation.signs 14 0x607276536320607287a154715371983081738073765375a1a4716320))).map Grid.toRows)
private def box27686_12_gram768_run0 : Option (Grid 12) := box27686_12_gram768_run0Rows.map Grid.ofRows
private theorem box27686_12_gram768_run0_eq : (box27686_12_gram767_left.bind (run row27686Orientation.signs 14 0x607276536320607287a154715371983081738073765375a1a4716320)) = box27686_12_gram768_run0 := by decide +kernel

private theorem box27686_12_gram768_run : box27686_12_gram767_left.bind (run row27686Orientation.signs 14 0x607276536320607287a154715371983081738073765375a1a4716320) = box27686_12_gram768_run0 :=
  box27686_12_gram768_run0_eq

private def box27686_12_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram768_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram768_left : Option (Grid 12) := box27686_12_gram768_leftRows.map Grid.ofRows
private theorem box27686_12_gram768_left_eq : splitChild? row27686Orientation.signs box27686_12_gram768_run0 0 0 3 7 (104241306060472) false = box27686_12_gram768_left := by decide +kernel

private def box27686_12_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram768_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram768_right : Option (Grid 12) := box27686_12_gram768_rightRows.map Grid.ofRows
private theorem box27686_12_gram768_right_eq : splitChild? row27686Orientation.signs box27686_12_gram768_run0 0 0 3 7 (104241306060472) true = box27686_12_gram768_right := by decide +kernel

private def box27686_12_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram768_left.bind (run row27686Orientation.signs 28 0x86b996b898b6967586719541762196b86175978391838671762161a5a6537653635263205273817321733270983080736072a37153717031))).map Grid.toRows)
private def box27686_12_gram769_run0 : Option (Grid 12) := box27686_12_gram769_run0Rows.map Grid.ofRows
private theorem box27686_12_gram769_run0_eq : (box27686_12_gram768_left.bind (run row27686Orientation.signs 28 0x86b996b898b6967586719541762196b86175978391838671762161a5a6537653635263205273817321733270983080736072a37153717031)) = box27686_12_gram769_run0 := by decide +kernel

private theorem box27686_12_gram769_run : box27686_12_gram768_left.bind (run row27686Orientation.signs 28 0x86b996b898b6967586719541762196b86175978391838671762161a5a6537653635263205273817321733270983080736072a37153717031) = box27686_12_gram769_run0 :=
  box27686_12_gram769_run0_eq

def box27686_12_gram769 : Tree 12 := .close 28 0x86b996b898b6967586719541762196b86175978391838671762161a5a6537653635263205273817321733270983080736072a37153717031
private theorem box27686_12_gram769_checked : box27686_12_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram769_run (by decide +kernel)

private def box27686_12_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram768_right.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b7839783918381732173807376536072b06287a1a081a2714051983190315031637032709830b0a8a983918381732173a0738073507376536072a37163715371437170316320))).map Grid.toRows)
private def box27686_12_gram770_run0 : Option (Grid 12) := box27686_12_gram770_run0Rows.map Grid.ofRows
private theorem box27686_12_gram770_run0_eq : (box27686_12_gram768_right.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b7839783918381732173807376536072b06287a1a081a2714051983190315031637032709830b0a8a983918381732173a0738073507376536072a37163715371437170316320)) = box27686_12_gram770_run0 := by decide +kernel

private def box27686_12_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram770_run0.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b78397839183))).map Grid.toRows)
private def box27686_12_gram770_run32 : Option (Grid 12) := box27686_12_gram770_run32Rows.map Grid.ofRows
private theorem box27686_12_gram770_run32_eq : (box27686_12_gram770_run0.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b78397839183)) = box27686_12_gram770_run32 := by decide +kernel

private def box27686_12_gram770_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram770_run32.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640))).map Grid.toRows)
private def box27686_12_gram770_run64 : Option (Grid 12) := box27686_12_gram770_run64Rows.map Grid.ofRows
private theorem box27686_12_gram770_run64_eq : (box27686_12_gram770_run32.bind (run row27686Orientation.signs 32 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640)) = box27686_12_gram770_run64 := by decide +kernel

private def box27686_12_gram770_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram770_run64.bind (run row27686Orientation.signs 18 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685))).map Grid.toRows)
private def box27686_12_gram770_run96 : Option (Grid 12) := box27686_12_gram770_run96Rows.map Grid.ofRows
private theorem box27686_12_gram770_run96_eq : (box27686_12_gram770_run64.bind (run row27686Orientation.signs 18 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685)) = box27686_12_gram770_run96 := by decide +kernel

private theorem box27686_12_gram770_run : box27686_12_gram768_right.bind (run row27686Orientation.signs 114 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b7839783918381732173807376536072b06287a1a081a2714051983190315031637032709830b0a8a983918381732173a0738073507376536072a37163715371437170316320) = box27686_12_gram770_run96 :=
  run_from_eq row27686Orientation.signs 32 82 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b7839783918381732173807376536072b06287a1a081a2714051983190315031637032709830b0a8a983918381732173a0738073507376536072a37163715371437170316320 box27686_12_gram770_run0_eq (run_from_eq row27686Orientation.signs 32 50 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b78397839183 box27686_12_gram770_run32_eq (run_from_eq row27686Orientation.signs 32 18 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640 box27686_12_gram770_run64_eq (box27686_12_gram770_run96_eq)))

def box27686_12_gram770 : Tree 12 := .close 114 0x218782b621868675617561827632b281b1802180637086b960a996b863a8b19782b6a685a9749783b79276929672b781983192a0a690864086b996b8b098b297b197817380736453b79296726072b06287a185a184a1b781a0819831903192a063708640b297b19764a5a974978391838573827381738073a65376536453607287a184a1b781a081a2719831903192a084904390b1806370b098a974b193b7839783918381732173807376536072b06287a1a081a2714051983190315031637032709830b0a8a983918381732173a0738073507376536072a37163715371437170316320
private theorem box27686_12_gram770_checked : box27686_12_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram770_run (by decide +kernel)

def box27686_12_gram768 : Tree 12 := .split 14 0x607276536320607287a154715371983081738073765375a1a4716320 3 7 (104241306060472) box27686_12_gram769 box27686_12_gram770
private theorem box27686_12_gram768_checked : box27686_12_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram768_run box27686_12_gram768_left_eq box27686_12_gram768_right_eq box27686_12_gram769_checked box27686_12_gram770_checked

private def box27686_12_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram767_right.bind (run row27686Orientation.signs 12 0x60727653632060725471405198308073507375a154a1a471))).map Grid.toRows)
private def box27686_12_gram771_run0 : Option (Grid 12) := box27686_12_gram771_run0Rows.map Grid.ofRows
private theorem box27686_12_gram771_run0_eq : (box27686_12_gram767_right.bind (run row27686Orientation.signs 12 0x60727653632060725471405198308073507375a154a1a471)) = box27686_12_gram771_run0 := by decide +kernel

private theorem box27686_12_gram771_run : box27686_12_gram767_right.bind (run row27686Orientation.signs 12 0x60727653632060725471405198308073507375a154a1a471) = box27686_12_gram771_run0 :=
  box27686_12_gram771_run0_eq

private def box27686_12_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram771_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram771_left : Option (Grid 12) := box27686_12_gram771_leftRows.map Grid.ofRows
private theorem box27686_12_gram771_left_eq : splitChild? row27686Orientation.signs box27686_12_gram771_run0 0 0 3 7 (104241306060472) false = box27686_12_gram771_left := by decide +kernel

private def box27686_12_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram771_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram771_right : Option (Grid 12) := box27686_12_gram771_rightRows.map Grid.ofRows
private theorem box27686_12_gram771_right_eq : splitChild? row27686Orientation.signs box27686_12_gram771_run0 0 0 3 7 (104241306060472) true = box27686_12_gram771_right := by decide +kernel

private def box27686_12_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram771_left.bind (run row27686Orientation.signs 22 0x8173983061a58073a6537653635287a19541439063205273217360724051503132707653a371537170316320))).map Grid.toRows)
private def box27686_12_gram772_run0 : Option (Grid 12) := box27686_12_gram772_run0Rows.map Grid.ofRows
private theorem box27686_12_gram772_run0_eq : (box27686_12_gram771_left.bind (run row27686Orientation.signs 22 0x8173983061a58073a6537653635287a19541439063205273217360724051503132707653a371537170316320)) = box27686_12_gram772_run0 := by decide +kernel

private theorem box27686_12_gram772_run : box27686_12_gram771_left.bind (run row27686Orientation.signs 22 0x8173983061a58073a6537653635287a19541439063205273217360724051503132707653a371537170316320) = box27686_12_gram772_run0 :=
  box27686_12_gram772_run0_eq

private def box27686_12_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram772_run0 0 0 1 7 (-25880517724966) false).map Grid.toRows)
private def box27686_12_gram772_left : Option (Grid 12) := box27686_12_gram772_leftRows.map Grid.ofRows
private theorem box27686_12_gram772_left_eq : splitChild? row27686Orientation.signs box27686_12_gram772_run0 0 0 1 7 (-25880517724966) false = box27686_12_gram772_left := by decide +kernel

private def box27686_12_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram772_run0 0 0 1 7 (-25880517724966) true).map Grid.toRows)
private def box27686_12_gram772_right : Option (Grid 12) := box27686_12_gram772_rightRows.map Grid.ofRows
private theorem box27686_12_gram772_right_eq : splitChild? row27686Orientation.signs box27686_12_gram772_run0 0 0 1 7 (-25880517724966) true = box27686_12_gram772_right := by decide +kernel

private def box27686_12_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram772_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a18671537143719541762184a021a043a761a591749783a0738073a6539143a07275a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_12_gram773_run0 : Option (Grid 12) := box27686_12_gram773_run0Rows.map Grid.ofRows
private theorem box27686_12_gram773_run0_eq : (box27686_12_gram772_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a18671537143719541762184a021a043a761a591749783a0738073a6539143a07275a1a4715471a37153714371a2717031)) = box27686_12_gram773_run0 := by decide +kernel

private theorem box27686_12_gram773_run : box27686_12_gram772_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a18671537143719541762184a021a043a761a591749783a0738073a6539143a07275a1a4715471a37153714371a2717031) = box27686_12_gram773_run0 :=
  box27686_12_gram773_run0_eq

def box27686_12_gram773 : Tree 12 := .close 32 0x98b696758675978385739753984387a18671537143719541762184a021a043a761a591749783a0738073a6539143a07275a1a4715471a37153714371a2717031
private theorem box27686_12_gram773_checked : box27686_12_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram773_run (by decide +kernel)

private def box27686_12_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram772_right.bind (run row27686Orientation.signs 23 0x873287a18261327086b996b896758675617597838573827381732173954387a175a1867154715371437170317621))).map Grid.toRows)
private def box27686_12_gram774_run0 : Option (Grid 12) := box27686_12_gram774_run0Rows.map Grid.ofRows
private theorem box27686_12_gram774_run0_eq : (box27686_12_gram772_right.bind (run row27686Orientation.signs 23 0x873287a18261327086b996b896758675617597838573827381732173954387a175a1867154715371437170317621)) = box27686_12_gram774_run0 := by decide +kernel

private theorem box27686_12_gram774_run : box27686_12_gram772_right.bind (run row27686Orientation.signs 23 0x873287a18261327086b996b896758675617597838573827381732173954387a175a1867154715371437170317621) = box27686_12_gram774_run0 :=
  box27686_12_gram774_run0_eq

def box27686_12_gram774 : Tree 12 := .close 23 0x873287a18261327086b996b896758675617597838573827381732173954387a175a1867154715371437170317621
private theorem box27686_12_gram774_checked : box27686_12_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram774_run (by decide +kernel)

def box27686_12_gram772 : Tree 12 := .split 22 0x8173983061a58073a6537653635287a19541439063205273217360724051503132707653a371537170316320 1 7 (-25880517724966) box27686_12_gram773 box27686_12_gram774
private theorem box27686_12_gram772_checked : box27686_12_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram771_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram772_run box27686_12_gram772_left_eq box27686_12_gram772_right_eq box27686_12_gram773_checked box27686_12_gram774_checked

private def box27686_12_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram771_right.bind (run row27686Orientation.signs 32 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472607287a184a184908173765387a1a271405143906320527381732173607287a150a14051503184a08490327043a7a983a07380737653a072a371637153717031))).map Grid.toRows)
private def box27686_12_gram775_run0 : Option (Grid 12) := box27686_12_gram775_run0Rows.map Grid.ofRows
private theorem box27686_12_gram775_run0_eq : (box27686_12_gram771_right.bind (run row27686Orientation.signs 32 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472607287a184a184908173765387a1a271405143906320527381732173607287a150a14051503184a08490327043a7a983a07380737653a072a371637153717031)) = box27686_12_gram775_run0 := by decide +kernel

private def box27686_12_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram775_run0.bind (run row27686Orientation.signs 32 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472))).map Grid.toRows)
private def box27686_12_gram775_run32 : Option (Grid 12) := box27686_12_gram775_run32Rows.map Grid.ofRows
private theorem box27686_12_gram775_run32_eq : (box27686_12_gram775_run0.bind (run row27686Orientation.signs 32 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472)) = box27686_12_gram775_run32 := by decide +kernel

private def box27686_12_gram775_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram775_run32.bind (run row27686Orientation.signs 5 0x7692607296b876928640))).map Grid.toRows)
private def box27686_12_gram775_run64 : Option (Grid 12) := box27686_12_gram775_run64Rows.map Grid.ofRows
private theorem box27686_12_gram775_run64_eq : (box27686_12_gram775_run32.bind (run row27686Orientation.signs 5 0x7692607296b876928640)) = box27686_12_gram775_run64 := by decide +kernel

private theorem box27686_12_gram775_run : box27686_12_gram771_right.bind (run row27686Orientation.signs 69 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472607287a184a184908173765387a1a271405143906320527381732173607287a150a14051503184a08490327043a7a983a07380737653a072a371637153717031) = box27686_12_gram775_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472607287a184a184908173765387a1a271405143906320527381732173607287a150a14051503184a08490327043a7a983a07380737653a072a371637153717031 box27686_12_gram775_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472 box27686_12_gram775_run32_eq (box27686_12_gram775_run64_eq))

private def box27686_12_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram775_run64 0 0 1 7 (-25880517724966) false).map Grid.toRows)
private def box27686_12_gram775_left : Option (Grid 12) := box27686_12_gram775_leftRows.map Grid.ofRows
private theorem box27686_12_gram775_left_eq : splitChild? row27686Orientation.signs box27686_12_gram775_run64 0 0 1 7 (-25880517724966) false = box27686_12_gram775_left := by decide +kernel

private def box27686_12_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram775_run64 0 0 1 7 (-25880517724966) true).map Grid.toRows)
private def box27686_12_gram775_right : Option (Grid 12) := box27686_12_gram775_rightRows.map Grid.ofRows
private theorem box27686_12_gram775_right_eq : splitChild? row27686Orientation.signs box27686_12_gram775_run64 0 0 1 7 (-25880517724966) true = box27686_12_gram775_right := by decide +kernel

private def box27686_12_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram775_left.bind (run row27686Orientation.signs 31 0x98b6967586759783975398438571437195418541762184a021a043a761a5917497839183a0738073a653635287a175a1a4715471a3715371a27170316370))).map Grid.toRows)
private def box27686_12_gram776_run0 : Option (Grid 12) := box27686_12_gram776_run0Rows.map Grid.ofRows
private theorem box27686_12_gram776_run0_eq : (box27686_12_gram775_left.bind (run row27686Orientation.signs 31 0x98b6967586759783975398438571437195418541762184a021a043a761a5917497839183a0738073a653635287a175a1a4715471a3715371a27170316370)) = box27686_12_gram776_run0 := by decide +kernel

private theorem box27686_12_gram776_run : box27686_12_gram775_left.bind (run row27686Orientation.signs 31 0x98b6967586759783975398438571437195418541762184a021a043a761a5917497839183a0738073a653635287a175a1a4715471a3715371a27170316370) = box27686_12_gram776_run0 :=
  box27686_12_gram776_run0_eq

def box27686_12_gram776 : Tree 12 := .close 31 0x98b6967586759783975398438571437195418541762184a021a043a761a5917497839183a0738073a653635287a175a1a4715471a3715371a27170316370
private theorem box27686_12_gram776_checked : box27686_12_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram775_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram776_run (by decide +kernel)

private def box27686_12_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram775_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857353719541762121a0983021a761a5a0738073a653a072635287a175a15471a3715371a27170316370))).map Grid.toRows)
private def box27686_12_gram777_run0 : Option (Grid 12) := box27686_12_gram777_run0Rows.map Grid.ofRows
private theorem box27686_12_gram777_run0_eq : (box27686_12_gram775_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857353719541762121a0983021a761a5a0738073a653a072635287a175a15471a3715371a27170316370)) = box27686_12_gram777_run0 := by decide +kernel

private theorem box27686_12_gram777_run : box27686_12_gram775_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857353719541762121a0983021a761a5a0738073a653a072635287a175a15471a3715371a27170316370) = box27686_12_gram777_run0 :=
  box27686_12_gram777_run0_eq

def box27686_12_gram777 : Tree 12 := .close 27 0x86b996b898b6967586759783857353719541762121a0983021a761a5a0738073a653a072635287a175a15471a3715371a27170316370
private theorem box27686_12_gram777_checked : box27686_12_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram775_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram777_run (by decide +kernel)

def box27686_12_gram775 : Tree 12 := .split 69 0x7692607296b87692864096b86453607263708640645376926072637096b87692864096b8645360726370864064537692967284a192a0632096b8a9749783817386409830807364536472607287a184a184908173765387a1a271405143906320527381732173607287a150a14051503184a08490327043a7a983a07380737653a072a371637153717031 1 7 (-25880517724966) box27686_12_gram776 box27686_12_gram777
private theorem box27686_12_gram775_checked : box27686_12_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram771_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram775_run box27686_12_gram775_left_eq box27686_12_gram775_right_eq box27686_12_gram776_checked box27686_12_gram777_checked

def box27686_12_gram771 : Tree 12 := .split 12 0x60727653632060725471405198308073507375a154a1a471 3 7 (104241306060472) box27686_12_gram772 box27686_12_gram775
private theorem box27686_12_gram771_checked : box27686_12_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram771_run box27686_12_gram771_left_eq box27686_12_gram771_right_eq box27686_12_gram772_checked box27686_12_gram775_checked

def box27686_12_gram767 : Tree 12 := .split 4 0x3270914343717031 1 10 (78228204475852) box27686_12_gram768 box27686_12_gram771
private theorem box27686_12_gram767_checked : box27686_12_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram765_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram767_run box27686_12_gram767_left_eq box27686_12_gram767_right_eq box27686_12_gram768_checked box27686_12_gram771_checked

def box27686_12_gram765 : Tree 12 := .split 1 0x9230 1 7 (-31696927363953) box27686_12_gram766 box27686_12_gram767
private theorem box27686_12_gram765_checked : box27686_12_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram755_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram765_run box27686_12_gram765_left_eq box27686_12_gram765_right_eq box27686_12_gram766_checked box27686_12_gram767_checked

def box27686_12_gram755 : Tree 12 := .split 2 0x87a175a1 3 7 (98244370150290) box27686_12_gram756 box27686_12_gram765
theorem box27686_12_gram755_checked : box27686_12_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram754_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram755_run box27686_12_gram755_left_eq box27686_12_gram755_right_eq box27686_12_gram756_checked box27686_12_gram765_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
