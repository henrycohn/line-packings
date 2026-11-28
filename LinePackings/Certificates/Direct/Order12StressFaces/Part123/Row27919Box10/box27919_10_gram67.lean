module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram49_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_10_gram67_run0 : Option (Grid 12) := box27919_10_gram67_run0Rows.map Grid.ofRows
private theorem box27919_10_gram67_run0_eq : (box27919_10_gram49_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_10_gram67_run0 := by decide +kernel

private theorem box27919_10_gram67_run : box27919_10_gram49_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_10_gram67_run0 :=
  box27919_10_gram67_run0_eq

private def box27919_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram67_run0 0 0 3 7 (58801836223723) false).map Grid.toRows)
private def box27919_10_gram67_left : Option (Grid 12) := box27919_10_gram67_leftRows.map Grid.ofRows
private theorem box27919_10_gram67_left_eq : splitChild? row27919Orientation.signs box27919_10_gram67_run0 0 0 3 7 (58801836223723) false = box27919_10_gram67_left := by decide +kernel

private def box27919_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram67_run0 0 0 3 7 (58801836223723) true).map Grid.toRows)
private def box27919_10_gram67_right : Option (Grid 12) := box27919_10_gram67_rightRows.map Grid.ofRows
private theorem box27919_10_gram67_right_eq : splitChild? row27919Orientation.signs box27919_10_gram67_run0 0 0 3 7 (58801836223723) true = box27919_10_gram67_right := by decide +kernel

private def box27919_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram67_left.bind (run row27919Orientation.signs 4 0x8541947581739753))).map Grid.toRows)
private def box27919_10_gram68_run0 : Option (Grid 12) := box27919_10_gram68_run0Rows.map Grid.ofRows
private theorem box27919_10_gram68_run0_eq : (box27919_10_gram67_left.bind (run row27919Orientation.signs 4 0x8541947581739753)) = box27919_10_gram68_run0 := by decide +kernel

private theorem box27919_10_gram68_run : box27919_10_gram67_left.bind (run row27919Orientation.signs 4 0x8541947581739753) = box27919_10_gram68_run0 :=
  box27919_10_gram68_run0_eq

private def box27919_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram68_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram68_left : Option (Grid 12) := box27919_10_gram68_leftRows.map Grid.ofRows
private theorem box27919_10_gram68_left_eq : splitChild? row27919Orientation.signs box27919_10_gram68_run0 0 0 1 7 (-81005383912853) false = box27919_10_gram68_left := by decide +kernel

private def box27919_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram68_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram68_right : Option (Grid 12) := box27919_10_gram68_rightRows.map Grid.ofRows
private theorem box27919_10_gram68_right_eq : splitChild? row27919Orientation.signs box27919_10_gram68_run0 0 0 1 7 (-81005383912853) true = box27919_10_gram68_right := by decide +kernel

private def box27919_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram68_left.bind (run row27919Orientation.signs 3 0x547153717031))).map Grid.toRows)
private def box27919_10_gram69_run0 : Option (Grid 12) := box27919_10_gram69_run0Rows.map Grid.ofRows
private theorem box27919_10_gram69_run0_eq : (box27919_10_gram68_left.bind (run row27919Orientation.signs 3 0x547153717031)) = box27919_10_gram69_run0 := by decide +kernel

private theorem box27919_10_gram69_run : box27919_10_gram68_left.bind (run row27919Orientation.signs 3 0x547153717031) = box27919_10_gram69_run0 :=
  box27919_10_gram69_run0_eq

private def box27919_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram69_run0 0 0 3 7 (53069149997144) false).map Grid.toRows)
private def box27919_10_gram69_left : Option (Grid 12) := box27919_10_gram69_leftRows.map Grid.ofRows
private theorem box27919_10_gram69_left_eq : splitChild? row27919Orientation.signs box27919_10_gram69_run0 0 0 3 7 (53069149997144) false = box27919_10_gram69_left := by decide +kernel

private def box27919_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram69_run0 0 0 3 7 (53069149997144) true).map Grid.toRows)
private def box27919_10_gram69_right : Option (Grid 12) := box27919_10_gram69_rightRows.map Grid.ofRows
private theorem box27919_10_gram69_right_eq : splitChild? row27919Orientation.signs box27919_10_gram69_run0 0 0 3 7 (53069149997144) true = box27919_10_gram69_right := by decide +kernel

private def box27919_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram69_left.bind (run row27919Orientation.signs 32 0x6397763263977632637063976073763263b99673763263b9968363b9b37576529681b387b785a19461849873857352739173985397539453637276526152847153414231403132708573527381732173437170313270))).map Grid.toRows)
private def box27919_10_gram70_run0 : Option (Grid 12) := box27919_10_gram70_run0Rows.map Grid.ofRows
private theorem box27919_10_gram70_run0_eq : (box27919_10_gram69_left.bind (run row27919Orientation.signs 32 0x6397763263977632637063976073763263b99673763263b9968363b9b37576529681b387b785a19461849873857352739173985397539453637276526152847153414231403132708573527381732173437170313270)) = box27919_10_gram70_run0 := by decide +kernel

private def box27919_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram70_run0.bind (run row27919Orientation.signs 11 0x6397763263977632637063976073763263b996737632))).map Grid.toRows)
private def box27919_10_gram70_run32 : Option (Grid 12) := box27919_10_gram70_run32Rows.map Grid.ofRows
private theorem box27919_10_gram70_run32_eq : (box27919_10_gram70_run0.bind (run row27919Orientation.signs 11 0x6397763263977632637063976073763263b996737632)) = box27919_10_gram70_run32 := by decide +kernel

private theorem box27919_10_gram70_run : box27919_10_gram69_left.bind (run row27919Orientation.signs 43 0x6397763263977632637063976073763263b99673763263b9968363b9b37576529681b387b785a19461849873857352739173985397539453637276526152847153414231403132708573527381732173437170313270) = box27919_10_gram70_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0x6397763263977632637063976073763263b99673763263b9968363b9b37576529681b387b785a19461849873857352739173985397539453637276526152847153414231403132708573527381732173437170313270 box27919_10_gram70_run0_eq (box27919_10_gram70_run32_eq)

private def box27919_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram70_run32 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram70_left : Option (Grid 12) := box27919_10_gram70_leftRows.map Grid.ofRows
private theorem box27919_10_gram70_left_eq : splitChild? row27919Orientation.signs box27919_10_gram70_run32 0 0 1 7 (-86665350417713) false = box27919_10_gram70_left := by decide +kernel

private def box27919_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram70_run32 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram70_right : Option (Grid 12) := box27919_10_gram70_rightRows.map Grid.ofRows
private theorem box27919_10_gram70_right_eq : splitChild? row27919Orientation.signs box27919_10_gram70_run32 0 0 1 7 (-86665350417713) true = box27919_10_gram70_right := by decide +kernel

private def box27919_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram70_left.bind (run row27919Orientation.signs 16 0x52a9a295a574a2749253a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram71_run0 : Option (Grid 12) := box27919_10_gram71_run0Rows.map Grid.ofRows
private theorem box27919_10_gram71_run0_eq : (box27919_10_gram70_left.bind (run row27919Orientation.signs 16 0x52a9a295a574a2749253a79153413270a1949173975394535471537143717031)) = box27919_10_gram71_run0 := by decide +kernel

private theorem box27919_10_gram71_run : box27919_10_gram70_left.bind (run row27919Orientation.signs 16 0x52a9a295a574a2749253a79153413270a1949173975394535471537143717031) = box27919_10_gram71_run0 :=
  box27919_10_gram71_run0_eq

def box27919_10_gram71 : Tree 12 := .close 16 0x52a9a295a574a2749253a79153413270a1949173975394535471537143717031
private theorem box27919_10_gram71_checked : box27919_10_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram71_run (by decide +kernel)

private def box27919_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram70_right.bind (run row27919Orientation.signs 32 0x524052a942a992a5a295a574a76452735073945392537632a791648153414031637042703270639792a6a276a19496735273917361739753945360727632a7915471537143717031))).map Grid.toRows)
private def box27919_10_gram72_run0 : Option (Grid 12) := box27919_10_gram72_run0Rows.map Grid.ofRows
private theorem box27919_10_gram72_run0_eq : (box27919_10_gram70_right.bind (run row27919Orientation.signs 32 0x524052a942a992a5a295a574a76452735073945392537632a791648153414031637042703270639792a6a276a19496735273917361739753945360727632a7915471537143717031)) = box27919_10_gram72_run0 := by decide +kernel

private def box27919_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram72_run0.bind (run row27919Orientation.signs 4 0x524052a942a992a5))).map Grid.toRows)
private def box27919_10_gram72_run32 : Option (Grid 12) := box27919_10_gram72_run32Rows.map Grid.ofRows
private theorem box27919_10_gram72_run32_eq : (box27919_10_gram72_run0.bind (run row27919Orientation.signs 4 0x524052a942a992a5)) = box27919_10_gram72_run32 := by decide +kernel

private theorem box27919_10_gram72_run : box27919_10_gram70_right.bind (run row27919Orientation.signs 36 0x524052a942a992a5a295a574a76452735073945392537632a791648153414031637042703270639792a6a276a19496735273917361739753945360727632a7915471537143717031) = box27919_10_gram72_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x524052a942a992a5a295a574a76452735073945392537632a791648153414031637042703270639792a6a276a19496735273917361739753945360727632a7915471537143717031 box27919_10_gram72_run0_eq (box27919_10_gram72_run32_eq)

def box27919_10_gram72 : Tree 12 := .close 36 0x524052a942a992a5a295a574a76452735073945392537632a791648153414031637042703270639792a6a276a19496735273917361739753945360727632a7915471537143717031
private theorem box27919_10_gram72_checked : box27919_10_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram72_run (by decide +kernel)

def box27919_10_gram70 : Tree 12 := .split 43 0x6397763263977632637063976073763263b99673763263b9968363b9b37576529681b387b785a19461849873857352739173985397539453637276526152847153414231403132708573527381732173437170313270 1 7 (-86665350417713) box27919_10_gram71 box27919_10_gram72
private theorem box27919_10_gram70_checked : box27919_10_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram70_run box27919_10_gram70_left_eq box27919_10_gram70_right_eq box27919_10_gram71_checked box27919_10_gram72_checked

private def box27919_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram69_right.bind (run row27919Orientation.signs 2 0x21733270))).map Grid.toRows)
private def box27919_10_gram73_run0 : Option (Grid 12) := box27919_10_gram73_run0Rows.map Grid.ofRows
private theorem box27919_10_gram73_run0_eq : (box27919_10_gram69_right.bind (run row27919Orientation.signs 2 0x21733270)) = box27919_10_gram73_run0 := by decide +kernel

private theorem box27919_10_gram73_run : box27919_10_gram69_right.bind (run row27919Orientation.signs 2 0x21733270) = box27919_10_gram73_run0 :=
  box27919_10_gram73_run0_eq

private def box27919_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram73_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram73_left : Option (Grid 12) := box27919_10_gram73_leftRows.map Grid.ofRows
private theorem box27919_10_gram73_left_eq : splitChild? row27919Orientation.signs box27919_10_gram73_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram73_left := by decide +kernel

private def box27919_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram73_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram73_right : Option (Grid 12) := box27919_10_gram73_rightRows.map Grid.ofRows
private theorem box27919_10_gram73_right_eq : splitChild? row27919Orientation.signs box27919_10_gram73_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram73_right := by decide +kernel

private def box27919_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram73_left.bind (run row27919Orientation.signs 21 0xa592a53292a5a395a295a574a27452739253a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram74_run0 : Option (Grid 12) := box27919_10_gram74_run0Rows.map Grid.ofRows
private theorem box27919_10_gram74_run0_eq : (box27919_10_gram73_left.bind (run row27919Orientation.signs 21 0xa592a53292a5a395a295a574a27452739253a791534142313270a1949173975394535471537143717031)) = box27919_10_gram74_run0 := by decide +kernel

private theorem box27919_10_gram74_run : box27919_10_gram73_left.bind (run row27919Orientation.signs 21 0xa592a53292a5a395a295a574a27452739253a791534142313270a1949173975394535471537143717031) = box27919_10_gram74_run0 :=
  box27919_10_gram74_run0_eq

def box27919_10_gram74 : Tree 12 := .close 21 0xa592a53292a5a395a295a574a27452739253a791534142313270a1949173975394535471537143717031
private theorem box27919_10_gram74_checked : box27919_10_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram74_run (by decide +kernel)

private def box27919_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram73_right.bind (run row27919Orientation.signs 21 0xa593a543a352a395a295a574a27452739253a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram75_run0 : Option (Grid 12) := box27919_10_gram75_run0Rows.map Grid.ofRows
private theorem box27919_10_gram75_run0_eq : (box27919_10_gram73_right.bind (run row27919Orientation.signs 21 0xa593a543a352a395a295a574a27452739253a791534142313270a1949173975394535471537143717031)) = box27919_10_gram75_run0 := by decide +kernel

private theorem box27919_10_gram75_run : box27919_10_gram73_right.bind (run row27919Orientation.signs 21 0xa593a543a352a395a295a574a27452739253a791534142313270a1949173975394535471537143717031) = box27919_10_gram75_run0 :=
  box27919_10_gram75_run0_eq

def box27919_10_gram75 : Tree 12 := .close 21 0xa593a543a352a395a295a574a27452739253a791534142313270a1949173975394535471537143717031
private theorem box27919_10_gram75_checked : box27919_10_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram75_run (by decide +kernel)

def box27919_10_gram73 : Tree 12 := .split 2 0x21733270 1 7 (-86665350417713) box27919_10_gram74 box27919_10_gram75
private theorem box27919_10_gram73_checked : box27919_10_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram73_run box27919_10_gram73_left_eq box27919_10_gram73_right_eq box27919_10_gram74_checked box27919_10_gram75_checked

def box27919_10_gram69 : Tree 12 := .split 3 0x547153717031 3 7 (53069149997144) box27919_10_gram70 box27919_10_gram73
private theorem box27919_10_gram69_checked : box27919_10_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram69_run box27919_10_gram69_left_eq box27919_10_gram69_right_eq box27919_10_gram70_checked box27919_10_gram73_checked

private def box27919_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram68_right.bind (run row27919Orientation.signs 8 0x61525273847153413270817343717031))).map Grid.toRows)
private def box27919_10_gram76_run0 : Option (Grid 12) := box27919_10_gram76_run0Rows.map Grid.ofRows
private theorem box27919_10_gram76_run0_eq : (box27919_10_gram68_right.bind (run row27919Orientation.signs 8 0x61525273847153413270817343717031)) = box27919_10_gram76_run0 := by decide +kernel

private theorem box27919_10_gram76_run : box27919_10_gram68_right.bind (run row27919Orientation.signs 8 0x61525273847153413270817343717031) = box27919_10_gram76_run0 :=
  box27919_10_gram76_run0_eq

private def box27919_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram76_run0 0 0 3 7 (53069149997144) false).map Grid.toRows)
private def box27919_10_gram76_left : Option (Grid 12) := box27919_10_gram76_leftRows.map Grid.ofRows
private theorem box27919_10_gram76_left_eq : splitChild? row27919Orientation.signs box27919_10_gram76_run0 0 0 3 7 (53069149997144) false = box27919_10_gram76_left := by decide +kernel

private def box27919_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram76_run0 0 0 3 7 (53069149997144) true).map Grid.toRows)
private def box27919_10_gram76_right : Option (Grid 12) := box27919_10_gram76_rightRows.map Grid.ofRows
private theorem box27919_10_gram76_right_eq : splitChild? row27919Orientation.signs box27919_10_gram76_run0 0 0 3 7 (53069149997144) true = box27919_10_gram76_right := by decide +kernel

private def box27919_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram76_left.bind (run row27919Orientation.signs 27 0x6397763263b99673763263b9b387b785b37585737653637276529681987153413270b785618498738573527391738173975343717031))).map Grid.toRows)
private def box27919_10_gram77_run0 : Option (Grid 12) := box27919_10_gram77_run0Rows.map Grid.ofRows
private theorem box27919_10_gram77_run0_eq : (box27919_10_gram76_left.bind (run row27919Orientation.signs 27 0x6397763263b99673763263b9b387b785b37585737653637276529681987153413270b785618498738573527391738173975343717031)) = box27919_10_gram77_run0 := by decide +kernel

private theorem box27919_10_gram77_run : box27919_10_gram76_left.bind (run row27919Orientation.signs 27 0x6397763263b99673763263b9b387b785b37585737653637276529681987153413270b785618498738573527391738173975343717031) = box27919_10_gram77_run0 :=
  box27919_10_gram77_run0_eq

private def box27919_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram77_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram77_left : Option (Grid 12) := box27919_10_gram77_leftRows.map Grid.ofRows
private theorem box27919_10_gram77_left_eq : splitChild? row27919Orientation.signs box27919_10_gram77_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram77_left := by decide +kernel

private def box27919_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram77_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram77_right : Option (Grid 12) := box27919_10_gram77_rightRows.map Grid.ofRows
private theorem box27919_10_gram77_right_eq : splitChild? row27919Orientation.signs box27919_10_gram77_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram77_right := by decide +kernel

private def box27919_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram77_left.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a592a192a352a29192a6a276a574a17496735273217392537632a7915341637032706397527391739753a143607276325471537143717031))).map Grid.toRows)
private def box27919_10_gram78_run0 : Option (Grid 12) := box27919_10_gram78_run0Rows.map Grid.ofRows
private theorem box27919_10_gram78_run0_eq : (box27919_10_gram77_left.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a592a192a352a29192a6a276a574a17496735273217392537632a7915341637032706397527391739753a143607276325471537143717031)) = box27919_10_gram78_run0 := by decide +kernel

private theorem box27919_10_gram78_run : box27919_10_gram77_left.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a592a192a352a29192a6a276a574a17496735273217392537632a7915341637032706397527391739753a143607276325471537143717031) = box27919_10_gram78_run0 :=
  box27919_10_gram78_run0_eq

def box27919_10_gram78 : Tree 12 := .close 32 0x51a4a574a174a793a592a192a352a29192a6a276a574a17496735273217392537632a7915341637032706397527391739753a143607276325471537143717031
private theorem box27919_10_gram78_checked : box27919_10_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram78_run (by decide +kernel)

private def box27919_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram77_right.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a192a352763291326471639792a6a276a574a76496735273917361732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031))).map Grid.toRows)
private def box27919_10_gram79_run0 : Option (Grid 12) := box27919_10_gram79_run0Rows.map Grid.ofRows
private theorem box27919_10_gram79_run0_eq : (box27919_10_gram77_right.bind (run row27919Orientation.signs 32 0xa174a764a754a793a593a192a352763291326471639792a6a276a574a76496735273917361732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031)) = box27919_10_gram79_run0 := by decide +kernel

private def box27919_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram79_run0.bind (run row27919Orientation.signs 9 0xa174a764a754a793a593a192a35276329132))).map Grid.toRows)
private def box27919_10_gram79_run32 : Option (Grid 12) := box27919_10_gram79_run32Rows.map Grid.ofRows
private theorem box27919_10_gram79_run32_eq : (box27919_10_gram79_run0.bind (run row27919Orientation.signs 9 0xa174a764a754a793a593a192a35276329132)) = box27919_10_gram79_run32 := by decide +kernel

private theorem box27919_10_gram79_run : box27919_10_gram77_right.bind (run row27919Orientation.signs 41 0xa174a764a754a793a593a192a352763291326471639792a6a276a574a76496735273917361732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031) = box27919_10_gram79_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0xa174a764a754a793a593a192a352763291326471639792a6a276a574a76496735273917361732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031 box27919_10_gram79_run0_eq (box27919_10_gram79_run32_eq)

def box27919_10_gram79 : Tree 12 := .close 41 0xa174a764a754a793a593a192a352763291326471639792a6a276a574a76496735273917361732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031
private theorem box27919_10_gram79_checked : box27919_10_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram79_run (by decide +kernel)

def box27919_10_gram77 : Tree 12 := .split 27 0x6397763263b99673763263b9b387b785b37585737653637276529681987153413270b785618498738573527391738173975343717031 1 7 (-75345417407993) box27919_10_gram78 box27919_10_gram79
private theorem box27919_10_gram77_checked : box27919_10_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram77_run box27919_10_gram77_left_eq box27919_10_gram77_right_eq box27919_10_gram78_checked box27919_10_gram79_checked

private def box27919_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram76_right.bind (run row27919Orientation.signs 32 0x639776326397763263b99673763263b9b37596837653637263b9b387b785b375987385739753765363729681987153413270b785618485739173817397537653637243717031))).map Grid.toRows)
private def box27919_10_gram80_run0 : Option (Grid 12) := box27919_10_gram80_run0Rows.map Grid.ofRows
private theorem box27919_10_gram80_run0_eq : (box27919_10_gram76_right.bind (run row27919Orientation.signs 32 0x639776326397763263b99673763263b9b37596837653637263b9b387b785b375987385739753765363729681987153413270b785618485739173817397537653637243717031)) = box27919_10_gram80_run0 := by decide +kernel

private def box27919_10_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram80_run0.bind (run row27919Orientation.signs 3 0x639776326397))).map Grid.toRows)
private def box27919_10_gram80_run32 : Option (Grid 12) := box27919_10_gram80_run32Rows.map Grid.ofRows
private theorem box27919_10_gram80_run32_eq : (box27919_10_gram80_run0.bind (run row27919Orientation.signs 3 0x639776326397)) = box27919_10_gram80_run32 := by decide +kernel

private theorem box27919_10_gram80_run : box27919_10_gram76_right.bind (run row27919Orientation.signs 35 0x639776326397763263b99673763263b9b37596837653637263b9b387b785b375987385739753765363729681987153413270b785618485739173817397537653637243717031) = box27919_10_gram80_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x639776326397763263b99673763263b9b37596837653637263b9b387b785b375987385739753765363729681987153413270b785618485739173817397537653637243717031 box27919_10_gram80_run0_eq (box27919_10_gram80_run32_eq)

private def box27919_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram80_run32 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram80_left : Option (Grid 12) := box27919_10_gram80_leftRows.map Grid.ofRows
private theorem box27919_10_gram80_left_eq : splitChild? row27919Orientation.signs box27919_10_gram80_run32 0 0 1 7 (-75345417407993) false = box27919_10_gram80_left := by decide +kernel

private def box27919_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram80_run32 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram80_right : Option (Grid 12) := box27919_10_gram80_rightRows.map Grid.ofRows
private theorem box27919_10_gram80_right_eq : splitChild? row27919Orientation.signs box27919_10_gram80_run32 0 0 1 7 (-75345417407993) true = box27919_10_gram80_right := by decide +kernel

private def box27919_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram80_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a3527632a29164719720639792a6a2766184a574a174908398739673527361732173975392537632a79184715341637032706397a194917380736073975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram81_run0 : Option (Grid 12) := box27919_10_gram81_run0Rows.map Grid.ofRows
private theorem box27919_10_gram81_run0_eq : (box27919_10_gram80_left.bind (run row27919Orientation.signs 32 0x32a5a395a295a574a764a793a5939253a3527632a29164719720639792a6a2766184a574a174908398739673527361732173975392537632a79184715341637032706397a194917380736073975394535471537143717031)) = box27919_10_gram81_run0 := by decide +kernel

private def box27919_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram81_run0.bind (run row27919Orientation.signs 12 0x32a5a395a295a574a764a793a5939253a3527632a2916471))).map Grid.toRows)
private def box27919_10_gram81_run32 : Option (Grid 12) := box27919_10_gram81_run32Rows.map Grid.ofRows
private theorem box27919_10_gram81_run32_eq : (box27919_10_gram81_run0.bind (run row27919Orientation.signs 12 0x32a5a395a295a574a764a793a5939253a3527632a2916471)) = box27919_10_gram81_run32 := by decide +kernel

private theorem box27919_10_gram81_run : box27919_10_gram80_left.bind (run row27919Orientation.signs 44 0x32a5a395a295a574a764a793a5939253a3527632a29164719720639792a6a2766184a574a174908398739673527361732173975392537632a79184715341637032706397a194917380736073975394535471537143717031) = box27919_10_gram81_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x32a5a395a295a574a764a793a5939253a3527632a29164719720639792a6a2766184a574a174908398739673527361732173975392537632a79184715341637032706397a194917380736073975394535471537143717031 box27919_10_gram81_run0_eq (box27919_10_gram81_run32_eq)

def box27919_10_gram81 : Tree 12 := .close 44 0x32a5a395a295a574a764a793a5939253a3527632a29164719720639792a6a2766184a574a174908398739673527361732173975392537632a79184715341637032706397a194917380736073975394535471537143717031
private theorem box27919_10_gram81_checked : box27919_10_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram80_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram81_run (by decide +kernel)

private def box27919_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram80_right.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a593a192a352a29192a6a276a574a174a7649673527391732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031))).map Grid.toRows)
private def box27919_10_gram82_run0 : Option (Grid 12) := box27919_10_gram82_run0Rows.map Grid.ofRows
private theorem box27919_10_gram82_run0_eq : (box27919_10_gram80_right.bind (run row27919Orientation.signs 32 0x51a4a574a174a793a593a192a352a29192a6a276a574a174a7649673527391732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031)) = box27919_10_gram82_run0 := by decide +kernel

private def box27919_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram82_run0.bind (run row27919Orientation.signs 6 0x51a4a574a174a793a593a192))).map Grid.toRows)
private def box27919_10_gram82_run32 : Option (Grid 12) := box27919_10_gram82_run32Rows.map Grid.ofRows
private theorem box27919_10_gram82_run32_eq : (box27919_10_gram82_run0.bind (run row27919Orientation.signs 6 0x51a4a574a174a793a593a192)) = box27919_10_gram82_run32 := by decide +kernel

private theorem box27919_10_gram82_run : box27919_10_gram80_right.bind (run row27919Orientation.signs 38 0x51a4a574a174a793a593a192a352a29192a6a276a574a174a7649673527391732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031) = box27919_10_gram82_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x51a4a574a174a793a593a192a352a29192a6a276a574a174a7649673527391732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031 box27919_10_gram82_run0_eq (box27919_10_gram82_run32_eq)

def box27919_10_gram82 : Tree 12 := .close 38 0x51a4a574a174a793a593a192a352a29192a6a276a574a174a7649673527391732173975392537632a79164715341637032706397a19452739173617397539453607276325471537143717031
private theorem box27919_10_gram82_checked : box27919_10_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram80_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram82_run (by decide +kernel)

def box27919_10_gram80 : Tree 12 := .split 35 0x639776326397763263b99673763263b9b37596837653637263b9b387b785b375987385739753765363729681987153413270b785618485739173817397537653637243717031 1 7 (-75345417407993) box27919_10_gram81 box27919_10_gram82
private theorem box27919_10_gram80_checked : box27919_10_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram80_run box27919_10_gram80_left_eq box27919_10_gram80_right_eq box27919_10_gram81_checked box27919_10_gram82_checked

def box27919_10_gram76 : Tree 12 := .split 8 0x61525273847153413270817343717031 3 7 (53069149997144) box27919_10_gram77 box27919_10_gram80
private theorem box27919_10_gram76_checked : box27919_10_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram76_run box27919_10_gram76_left_eq box27919_10_gram76_right_eq box27919_10_gram77_checked box27919_10_gram80_checked

def box27919_10_gram68 : Tree 12 := .split 4 0x8541947581739753 1 7 (-81005383912853) box27919_10_gram69 box27919_10_gram76
private theorem box27919_10_gram68_checked : box27919_10_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram68_run box27919_10_gram68_left_eq box27919_10_gram68_right_eq box27919_10_gram69_checked box27919_10_gram76_checked

private theorem box27919_10_gram83_run : box27919_10_gram67_right.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram67_right :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram67_right

private def box27919_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram67_right 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram83_left : Option (Grid 12) := box27919_10_gram83_leftRows.map Grid.ofRows
private theorem box27919_10_gram83_left_eq : splitChild? row27919Orientation.signs box27919_10_gram67_right 0 0 1 7 (-81005383912853) false = box27919_10_gram83_left := by decide +kernel

private def box27919_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram67_right 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram83_right : Option (Grid 12) := box27919_10_gram83_rightRows.map Grid.ofRows
private theorem box27919_10_gram83_right_eq : splitChild? row27919Orientation.signs box27919_10_gram67_right 0 0 1 7 (-81005383912853) true = box27919_10_gram83_right := by decide +kernel

private theorem box27919_10_gram84_run : box27919_10_gram83_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram83_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram83_left

private def box27919_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram83_left 0 0 3 7 (64534522450302) false).map Grid.toRows)
private def box27919_10_gram84_left : Option (Grid 12) := box27919_10_gram84_leftRows.map Grid.ofRows
private theorem box27919_10_gram84_left_eq : splitChild? row27919Orientation.signs box27919_10_gram83_left 0 0 3 7 (64534522450302) false = box27919_10_gram84_left := by decide +kernel

private def box27919_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram83_left 0 0 3 7 (64534522450302) true).map Grid.toRows)
private def box27919_10_gram84_right : Option (Grid 12) := box27919_10_gram84_rightRows.map Grid.ofRows
private theorem box27919_10_gram84_right_eq : splitChild? row27919Orientation.signs box27919_10_gram83_left 0 0 3 7 (64534522450302) true = box27919_10_gram84_right := by decide +kernel

private def box27919_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram84_left.bind (run row27919Orientation.signs 3 0x827332707031))).map Grid.toRows)
private def box27919_10_gram85_run0 : Option (Grid 12) := box27919_10_gram85_run0Rows.map Grid.ofRows
private theorem box27919_10_gram85_run0_eq : (box27919_10_gram84_left.bind (run row27919Orientation.signs 3 0x827332707031)) = box27919_10_gram85_run0 := by decide +kernel

private theorem box27919_10_gram85_run : box27919_10_gram84_left.bind (run row27919Orientation.signs 3 0x827332707031) = box27919_10_gram85_run0 :=
  box27919_10_gram85_run0_eq

private def box27919_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram85_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram85_left : Option (Grid 12) := box27919_10_gram85_leftRows.map Grid.ofRows
private theorem box27919_10_gram85_left_eq : splitChild? row27919Orientation.signs box27919_10_gram85_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram85_left := by decide +kernel

private def box27919_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram85_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram85_right : Option (Grid 12) := box27919_10_gram85_rightRows.map Grid.ofRows
private theorem box27919_10_gram85_right_eq : splitChild? row27919Orientation.signs box27919_10_gram85_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram85_right := by decide +kernel

private def box27919_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram85_left.bind (run row27919Orientation.signs 17 0xa354a593a352a395a5745273a7913270a19491739753945354715371437132717031))).map Grid.toRows)
private def box27919_10_gram86_run0 : Option (Grid 12) := box27919_10_gram86_run0Rows.map Grid.ofRows
private theorem box27919_10_gram86_run0_eq : (box27919_10_gram85_left.bind (run row27919Orientation.signs 17 0xa354a593a352a395a5745273a7913270a19491739753945354715371437132717031)) = box27919_10_gram86_run0 := by decide +kernel

private theorem box27919_10_gram86_run : box27919_10_gram85_left.bind (run row27919Orientation.signs 17 0xa354a593a352a395a5745273a7913270a19491739753945354715371437132717031) = box27919_10_gram86_run0 :=
  box27919_10_gram86_run0_eq

def box27919_10_gram86 : Tree 12 := .close 17 0xa354a593a352a395a5745273a7913270a19491739753945354715371437132717031
private theorem box27919_10_gram86_checked : box27919_10_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram85_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram86_run (by decide +kernel)

private def box27919_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram85_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram87_run0 : Option (Grid 12) := box27919_10_gram87_run0Rows.map Grid.ofRows
private theorem box27919_10_gram87_run0_eq : (box27919_10_gram85_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031)) = box27919_10_gram87_run0 := by decide +kernel

private theorem box27919_10_gram87_run : box27919_10_gram85_right.bind (run row27919Orientation.signs 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031) = box27919_10_gram87_run0 :=
  box27919_10_gram87_run0_eq

def box27919_10_gram87 : Tree 12 := .close 23 0xa354a593a352a395a295a574a27452739253a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_10_gram87_checked : box27919_10_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram87_run (by decide +kernel)

def box27919_10_gram85 : Tree 12 := .split 3 0x827332707031 1 7 (-86665350417713) box27919_10_gram86 box27919_10_gram87
private theorem box27919_10_gram85_checked : box27919_10_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram85_run box27919_10_gram85_left_eq box27919_10_gram85_right_eq box27919_10_gram86_checked box27919_10_gram87_checked

private def box27919_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram84_right.bind (run row27919Orientation.signs 4 0x8273327032717031))).map Grid.toRows)
private def box27919_10_gram88_run0 : Option (Grid 12) := box27919_10_gram88_run0Rows.map Grid.ofRows
private theorem box27919_10_gram88_run0_eq : (box27919_10_gram84_right.bind (run row27919Orientation.signs 4 0x8273327032717031)) = box27919_10_gram88_run0 := by decide +kernel

private theorem box27919_10_gram88_run : box27919_10_gram84_right.bind (run row27919Orientation.signs 4 0x8273327032717031) = box27919_10_gram88_run0 :=
  box27919_10_gram88_run0_eq

private def box27919_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram88_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram88_left : Option (Grid 12) := box27919_10_gram88_leftRows.map Grid.ofRows
private theorem box27919_10_gram88_left_eq : splitChild? row27919Orientation.signs box27919_10_gram88_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram88_left := by decide +kernel

private def box27919_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram88_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram88_right : Option (Grid 12) := box27919_10_gram88_rightRows.map Grid.ofRows
private theorem box27919_10_gram88_right_eq : splitChild? row27919Orientation.signs box27919_10_gram88_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram88_right := by decide +kernel

private def box27919_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram88_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a79153414231403132702130a19491739753945354715371437132717031))).map Grid.toRows)
private def box27919_10_gram89_run0 : Option (Grid 12) := box27919_10_gram89_run0Rows.map Grid.ofRows
private theorem box27919_10_gram89_run0_eq : (box27919_10_gram88_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a79153414231403132702130a19491739753945354715371437132717031)) = box27919_10_gram89_run0 := by decide +kernel

private theorem box27919_10_gram89_run : box27919_10_gram88_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a79153414231403132702130a19491739753945354715371437132717031) = box27919_10_gram89_run0 :=
  box27919_10_gram89_run0_eq

def box27919_10_gram89 : Tree 12 := .close 32 0x21a5217552a4a274a174a754a793a593a753a543a3524270a395a394a57452739453a79153414231403132702130a19491739753945354715371437132717031
private theorem box27919_10_gram89_checked : box27919_10_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram89_run (by decide +kernel)

private def box27919_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram88_right.bind (run row27919Orientation.signs 32 0x312021a992a532a5a395a295a574a154a793a593a1939253a543a352a391a295a574a274a1745273917397539253a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram90_run0 : Option (Grid 12) := box27919_10_gram90_run0Rows.map Grid.ofRows
private theorem box27919_10_gram90_run0_eq : (box27919_10_gram88_right.bind (run row27919Orientation.signs 32 0x312021a992a532a5a395a295a574a154a793a593a1939253a543a352a391a295a574a274a1745273917397539253a7915341423121803270a19491738073975394535471537143717031)) = box27919_10_gram90_run0 := by decide +kernel

private def box27919_10_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram90_run0.bind (run row27919Orientation.signs 5 0x312021a992a532a5a395))).map Grid.toRows)
private def box27919_10_gram90_run32 : Option (Grid 12) := box27919_10_gram90_run32Rows.map Grid.ofRows
private theorem box27919_10_gram90_run32_eq : (box27919_10_gram90_run0.bind (run row27919Orientation.signs 5 0x312021a992a532a5a395)) = box27919_10_gram90_run32 := by decide +kernel

private theorem box27919_10_gram90_run : box27919_10_gram88_right.bind (run row27919Orientation.signs 37 0x312021a992a532a5a395a295a574a154a793a593a1939253a543a352a391a295a574a274a1745273917397539253a7915341423121803270a19491738073975394535471537143717031) = box27919_10_gram90_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x312021a992a532a5a395a295a574a154a793a593a1939253a543a352a391a295a574a274a1745273917397539253a7915341423121803270a19491738073975394535471537143717031 box27919_10_gram90_run0_eq (box27919_10_gram90_run32_eq)

def box27919_10_gram90 : Tree 12 := .close 37 0x312021a992a532a5a395a295a574a154a793a593a1939253a543a352a391a295a574a274a1745273917397539253a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_10_gram90_checked : box27919_10_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram90_run (by decide +kernel)

def box27919_10_gram88 : Tree 12 := .split 4 0x8273327032717031 1 7 (-86665350417713) box27919_10_gram89 box27919_10_gram90
private theorem box27919_10_gram88_checked : box27919_10_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram88_run box27919_10_gram88_left_eq box27919_10_gram88_right_eq box27919_10_gram89_checked box27919_10_gram90_checked

def box27919_10_gram84 : Tree 12 := .split 0 0x0 3 7 (64534522450302) box27919_10_gram85 box27919_10_gram88
private theorem box27919_10_gram84_checked : box27919_10_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram83_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram84_run box27919_10_gram84_left_eq box27919_10_gram84_right_eq box27919_10_gram85_checked box27919_10_gram88_checked

private def box27919_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram83_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031))).map Grid.toRows)
private def box27919_10_gram91_run0 : Option (Grid 12) := box27919_10_gram91_run0Rows.map Grid.ofRows
private theorem box27919_10_gram91_run0_eq : (box27919_10_gram83_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031)) = box27919_10_gram91_run0 := by decide +kernel

private theorem box27919_10_gram91_run : box27919_10_gram83_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031) = box27919_10_gram91_run0 :=
  box27919_10_gram91_run0_eq

private def box27919_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram91_run0 0 0 3 7 (64534522450302) false).map Grid.toRows)
private def box27919_10_gram91_left : Option (Grid 12) := box27919_10_gram91_leftRows.map Grid.ofRows
private theorem box27919_10_gram91_left_eq : splitChild? row27919Orientation.signs box27919_10_gram91_run0 0 0 3 7 (64534522450302) false = box27919_10_gram91_left := by decide +kernel

private def box27919_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram91_run0 0 0 3 7 (64534522450302) true).map Grid.toRows)
private def box27919_10_gram91_right : Option (Grid 12) := box27919_10_gram91_rightRows.map Grid.ofRows
private theorem box27919_10_gram91_right_eq : splitChild? row27919Orientation.signs box27919_10_gram91_run0 0 0 3 7 (64534522450302) true = box27919_10_gram91_right := by decide +kernel

private def box27919_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram91_left.bind (run row27919Orientation.signs 2 0x21733270))).map Grid.toRows)
private def box27919_10_gram92_run0 : Option (Grid 12) := box27919_10_gram92_run0Rows.map Grid.ofRows
private theorem box27919_10_gram92_run0_eq : (box27919_10_gram91_left.bind (run row27919Orientation.signs 2 0x21733270)) = box27919_10_gram92_run0 := by decide +kernel

private theorem box27919_10_gram92_run : box27919_10_gram91_left.bind (run row27919Orientation.signs 2 0x21733270) = box27919_10_gram92_run0 :=
  box27919_10_gram92_run0_eq

private def box27919_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram92_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram92_left : Option (Grid 12) := box27919_10_gram92_leftRows.map Grid.ofRows
private theorem box27919_10_gram92_left_eq : splitChild? row27919Orientation.signs box27919_10_gram92_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram92_left := by decide +kernel

private def box27919_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram92_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram92_right : Option (Grid 12) := box27919_10_gram92_rightRows.map Grid.ofRows
private theorem box27919_10_gram92_right_eq : splitChild? row27919Orientation.signs box27919_10_gram92_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram92_right := by decide +kernel

private def box27919_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram92_left.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a79142313270a19491732173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram93_run0 : Option (Grid 12) := box27919_10_gram93_run0Rows.map Grid.ofRows
private theorem box27919_10_gram93_run0_eq : (box27919_10_gram92_left.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a79142313270a19491732173975394535471537143717031)) = box27919_10_gram93_run0 := by decide +kernel

private theorem box27919_10_gram93_run : box27919_10_gram92_left.bind (run row27919Orientation.signs 23 0x732032a5a395a574a274a793a593a352a574a2745273a79142313270a19491732173975394535471537143717031) = box27919_10_gram93_run0 :=
  box27919_10_gram93_run0_eq

def box27919_10_gram93 : Tree 12 := .close 23 0x732032a5a395a574a274a793a593a352a574a2745273a79142313270a19491732173975394535471537143717031
private theorem box27919_10_gram93_checked : box27919_10_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram93_run (by decide +kernel)

private def box27919_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram92_right.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a574a274a174a754a793a5939253a352a574a2745273a791534142313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram94_run0 : Option (Grid 12) := box27919_10_gram94_run0Rows.map Grid.ofRows
private theorem box27919_10_gram94_run0_eq : (box27919_10_gram92_right.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a574a274a174a754a793a5939253a352a574a2745273a791534142313270a1949173975394535471537143717031)) = box27919_10_gram94_run0 := by decide +kernel

private theorem box27919_10_gram94_run : box27919_10_gram92_right.bind (run row27919Orientation.signs 28 0x321021a992a532a5a395a574a274a174a754a793a5939253a352a574a2745273a791534142313270a1949173975394535471537143717031) = box27919_10_gram94_run0 :=
  box27919_10_gram94_run0_eq

def box27919_10_gram94 : Tree 12 := .close 28 0x321021a992a532a5a395a574a274a174a754a793a5939253a352a574a2745273a791534142313270a1949173975394535471537143717031
private theorem box27919_10_gram94_checked : box27919_10_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram94_run (by decide +kernel)

def box27919_10_gram92 : Tree 12 := .split 2 0x21733270 1 7 (-75345417407993) box27919_10_gram93 box27919_10_gram94
private theorem box27919_10_gram92_checked : box27919_10_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram91_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram92_run box27919_10_gram92_left_eq box27919_10_gram92_right_eq box27919_10_gram93_checked box27919_10_gram94_checked

private def box27919_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram91_right.bind (run row27919Orientation.signs 6 0x423140319783217343713270))).map Grid.toRows)
private def box27919_10_gram95_run0 : Option (Grid 12) := box27919_10_gram95_run0Rows.map Grid.ofRows
private theorem box27919_10_gram95_run0_eq : (box27919_10_gram91_right.bind (run row27919Orientation.signs 6 0x423140319783217343713270)) = box27919_10_gram95_run0 := by decide +kernel

private theorem box27919_10_gram95_run : box27919_10_gram91_right.bind (run row27919Orientation.signs 6 0x423140319783217343713270) = box27919_10_gram95_run0 :=
  box27919_10_gram95_run0_eq

private def box27919_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram95_run0 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27919_10_gram95_left : Option (Grid 12) := box27919_10_gram95_leftRows.map Grid.ofRows
private theorem box27919_10_gram95_left_eq : splitChild? row27919Orientation.signs box27919_10_gram95_run0 0 0 1 7 (-75345417407993) false = box27919_10_gram95_left := by decide +kernel

private def box27919_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram95_run0 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27919_10_gram95_right : Option (Grid 12) := box27919_10_gram95_rightRows.map Grid.ofRows
private theorem box27919_10_gram95_right_eq : splitChild? row27919Orientation.signs box27919_10_gram95_run0 0 0 1 7 (-75345417407993) true = box27919_10_gram95_right := by decide +kernel

private def box27919_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram95_left.bind (run row27919Orientation.signs 32 0x52a3a5935273a253a543a35232a5a395a295a574a793a593a352a291a574a274a174527321739253a79142703270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram96_run0 : Option (Grid 12) := box27919_10_gram96_run0Rows.map Grid.ofRows
private theorem box27919_10_gram96_run0_eq : (box27919_10_gram95_left.bind (run row27919Orientation.signs 32 0x52a3a5935273a253a543a35232a5a395a295a574a793a593a352a291a574a274a174527321739253a79142703270a19452739173975394535471537143717031)) = box27919_10_gram96_run0 := by decide +kernel

private theorem box27919_10_gram96_run : box27919_10_gram95_left.bind (run row27919Orientation.signs 32 0x52a3a5935273a253a543a35232a5a395a295a574a793a593a352a291a574a274a174527321739253a79142703270a19452739173975394535471537143717031) = box27919_10_gram96_run0 :=
  box27919_10_gram96_run0_eq

def box27919_10_gram96 : Tree 12 := .close 32 0x52a3a5935273a253a543a35232a5a395a295a574a793a593a352a291a574a274a174527321739253a79142703270a19452739173975394535471537143717031
private theorem box27919_10_gram96_checked : box27919_10_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram96_run (by decide +kernel)

private def box27919_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram95_right.bind (run row27919Orientation.signs 23 0x32a5a395a574a274a793a593a753a543a352a395a574a79153413270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram97_run0 : Option (Grid 12) := box27919_10_gram97_run0Rows.map Grid.ofRows
private theorem box27919_10_gram97_run0_eq : (box27919_10_gram95_right.bind (run row27919Orientation.signs 23 0x32a5a395a574a274a793a593a753a543a352a395a574a79153413270a19452739173975394535471537143717031)) = box27919_10_gram97_run0 := by decide +kernel

private theorem box27919_10_gram97_run : box27919_10_gram95_right.bind (run row27919Orientation.signs 23 0x32a5a395a574a274a793a593a753a543a352a395a574a79153413270a19452739173975394535471537143717031) = box27919_10_gram97_run0 :=
  box27919_10_gram97_run0_eq

def box27919_10_gram97 : Tree 12 := .close 23 0x32a5a395a574a274a793a593a753a543a352a395a574a79153413270a19452739173975394535471537143717031
private theorem box27919_10_gram97_checked : box27919_10_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram97_run (by decide +kernel)

def box27919_10_gram95 : Tree 12 := .split 6 0x423140319783217343713270 1 7 (-75345417407993) box27919_10_gram96 box27919_10_gram97
private theorem box27919_10_gram95_checked : box27919_10_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram95_run box27919_10_gram95_left_eq box27919_10_gram95_right_eq box27919_10_gram96_checked box27919_10_gram97_checked

def box27919_10_gram91 : Tree 12 := .split 6 0x987191738173975353717031 3 7 (64534522450302) box27919_10_gram92 box27919_10_gram95
private theorem box27919_10_gram91_checked : box27919_10_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram83_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram91_run box27919_10_gram91_left_eq box27919_10_gram91_right_eq box27919_10_gram92_checked box27919_10_gram95_checked

def box27919_10_gram83 : Tree 12 := .split 0 0x0 1 7 (-81005383912853) box27919_10_gram84 box27919_10_gram91
private theorem box27919_10_gram83_checked : box27919_10_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram83_run box27919_10_gram83_left_eq box27919_10_gram83_right_eq box27919_10_gram84_checked box27919_10_gram91_checked

def box27919_10_gram67 : Tree 12 := .split 2 0x43755471 3 7 (58801836223723) box27919_10_gram68 box27919_10_gram83
theorem box27919_10_gram67_checked : box27919_10_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram67_run box27919_10_gram67_left_eq box27919_10_gram67_right_eq box27919_10_gram68_checked box27919_10_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
