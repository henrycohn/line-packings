module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1344_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_19_gram1345_run0 : Option (Grid 12) := box27686_19_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1345_run0_eq : (box27686_19_gram1344_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_19_gram1345_run0 := by decide +kernel

private theorem box27686_19_gram1345_run : box27686_19_gram1344_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_19_gram1345_run0 :=
  box27686_19_gram1345_run0_eq

private def box27686_19_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1345_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1345_left : Option (Grid 12) := box27686_19_gram1345_leftRows.map Grid.ofRows
private theorem box27686_19_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1345_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1345_left := by decide +kernel

private def box27686_19_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1345_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1345_right : Option (Grid 12) := box27686_19_gram1345_rightRows.map Grid.ofRows
private theorem box27686_19_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1345_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1345_right := by decide +kernel

private def box27686_19_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1345_left.bind (run row27686Orientation.signs 11 0x5041217363725471537140313270a07275a143717031))).map Grid.toRows)
private def box27686_19_gram1346_run0 : Option (Grid 12) := box27686_19_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1346_run0_eq : (box27686_19_gram1345_left.bind (run row27686Orientation.signs 11 0x5041217363725471537140313270a07275a143717031)) = box27686_19_gram1346_run0 := by decide +kernel

private theorem box27686_19_gram1346_run : box27686_19_gram1345_left.bind (run row27686Orientation.signs 11 0x5041217363725471537140313270a07275a143717031) = box27686_19_gram1346_run0 :=
  box27686_19_gram1346_run0_eq

private def box27686_19_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1346_run0 0 0 1 10 (149622328250007) false).map Grid.toRows)
private def box27686_19_gram1346_left : Option (Grid 12) := box27686_19_gram1346_leftRows.map Grid.ofRows
private theorem box27686_19_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1346_run0 0 0 1 10 (149622328250007) false = box27686_19_gram1346_left := by decide +kernel

private def box27686_19_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1346_run0 0 0 1 10 (149622328250007) true).map Grid.toRows)
private def box27686_19_gram1346_right : Option (Grid 12) := box27686_19_gram1346_rightRows.map Grid.ofRows
private theorem box27686_19_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1346_run0 0 0 1 10 (149622328250007) true = box27686_19_gram1346_right := by decide +kernel

private def box27686_19_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1346_left.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a621984061a5a2738073a6537653914390436352a341403184a743a787a3527387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1347_run0 : Option (Grid 12) := box27686_19_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1347_run0_eq : (box27686_19_gram1346_left.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a621984061a5a2738073a6537653914390436352a341403184a743a787a3527387a175a1a471a371)) = box27686_19_gram1347_run0 := by decide +kernel

private theorem box27686_19_gram1347_run : box27686_19_gram1346_left.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a621984061a5a2738073a6537653914390436352a341403184a743a787a3527387a175a1a471a371) = box27686_19_gram1347_run0 :=
  box27686_19_gram1347_run0_eq

private def box27686_19_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1347_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1347_left : Option (Grid 12) := box27686_19_gram1347_leftRows.map Grid.ofRows
private theorem box27686_19_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1347_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1347_left := by decide +kernel

private def box27686_19_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1347_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1347_right : Option (Grid 12) := box27686_19_gram1347_rightRows.map Grid.ofRows
private theorem box27686_19_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1347_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1347_right := by decide +kernel

private def box27686_19_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1347_left.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a2732173807391439043a371437197317031a6213270))).map Grid.toRows)
private def box27686_19_gram1348_run0 : Option (Grid 12) := box27686_19_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1348_run0_eq : (box27686_19_gram1347_left.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a2732173807391439043a371437197317031a6213270)) = box27686_19_gram1348_run0 := by decide +kernel

private def box27686_19_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1348_run0.bind (run row27686Orientation.signs 17 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5))).map Grid.toRows)
private def box27686_19_gram1348_run32 : Option (Grid 12) := box27686_19_gram1348_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1348_run32_eq : (box27686_19_gram1348_run0.bind (run row27686Orientation.signs 17 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5)) = box27686_19_gram1348_run32 := by decide +kernel

private theorem box27686_19_gram1348_run : box27686_19_gram1347_left.bind (run row27686Orientation.signs 49 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a2732173807391439043a371437197317031a6213270) = box27686_19_gram1348_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a2732173807391439043a371437197317031a6213270 box27686_19_gram1348_run0_eq (box27686_19_gram1348_run32_eq)

def box27686_19_gram1348 : Tree 12 := .close 49 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a2732173807391439043a371437197317031a6213270
private theorem box27686_19_gram1348_checked : box27686_19_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1347_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1348_run (by decide +kernel)

private def box27686_19_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1347_right.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a27321738073a37197317031a6213270))).map Grid.toRows)
private def box27686_19_gram1349_run0 : Option (Grid 12) := box27686_19_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1349_run0_eq : (box27686_19_gram1347_right.bind (run row27686Orientation.signs 32 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a27321738073a37197317031a6213270)) = box27686_19_gram1349_run0 := by decide +kernel

private def box27686_19_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1349_run0.bind (run row27686Orientation.signs 14 0x9761763163b996b8b39898b661a596719731a6218621762198409740))).map Grid.toRows)
private def box27686_19_gram1349_run32 : Option (Grid 12) := box27686_19_gram1349_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1349_run32_eq : (box27686_19_gram1349_run0.bind (run row27686Orientation.signs 14 0x9761763163b996b8b39898b661a596719731a6218621762198409740)) = box27686_19_gram1349_run32 := by decide +kernel

private theorem box27686_19_gram1349_run : box27686_19_gram1347_right.bind (run row27686Orientation.signs 46 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a27321738073a37197317031a6213270) = box27686_19_gram1349_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a27321738073a37197317031a6213270 box27686_19_gram1349_run0_eq (box27686_19_gram1349_run32_eq)

def box27686_19_gram1349 : Tree 12 := .close 46 0x9761763163b996b8b39898b661a596719731a6218621762198409740914086b961a5a2738273217380739143904382a1967197314031a6217621327098409740914084a743a761a587a38493a27321738073a37197317031a6213270
private theorem box27686_19_gram1349_checked : box27686_19_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1347_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1349_run (by decide +kernel)

def box27686_19_gram1347 : Tree 12 := .split 25 0x61a5a62161a5a62161a5a621984061a5a2738073a6537653914390436352a341403184a743a787a3527387a175a1a471a371 3 7 (46907084466528) box27686_19_gram1348 box27686_19_gram1349
private theorem box27686_19_gram1347_checked : box27686_19_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1346_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1347_run box27686_19_gram1347_left_eq box27686_19_gram1347_right_eq box27686_19_gram1348_checked box27686_19_gram1349_checked

private def box27686_19_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1346_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031a62132a0a94061a587a3a27321738073a65376539143635284715371a051a3415041403132a084a743a7a67587a3a273527387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1350_run0 : Option (Grid 12) := box27686_19_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1350_run0_eq : (box27686_19_gram1346_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031a62132a0a94061a587a3a27321738073a65376539143635284715371a051a3415041403132a084a743a7a67587a3a273527387a175a154a182a1a471a371a051)) = box27686_19_gram1350_run0 := by decide +kernel

private def box27686_19_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1350_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031))).map Grid.toRows)
private def box27686_19_gram1350_run32 : Option (Grid 12) := box27686_19_gram1350_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1350_run32_eq : (box27686_19_gram1350_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031)) = box27686_19_gram1350_run32 := by decide +kernel

private def box27686_19_gram1350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1350_run32.bind (run row27686Orientation.signs 13 0x409884a798b687a3a38287328261862186b996b898b661a58273))).map Grid.toRows)
private def box27686_19_gram1350_run64 : Option (Grid 12) := box27686_19_gram1350_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1350_run64_eq : (box27686_19_gram1350_run32.bind (run row27686Orientation.signs 13 0x409884a798b687a3a38287328261862186b996b898b661a58273)) = box27686_19_gram1350_run64 := by decide +kernel

private theorem box27686_19_gram1350_run : box27686_19_gram1346_right.bind (run row27686Orientation.signs 77 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031a62132a0a94061a587a3a27321738073a65376539143635284715371a051a3415041403132a084a743a7a67587a3a273527387a175a154a182a1a471a371a051) = box27686_19_gram1350_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031a62132a0a94061a587a3a27321738073a65376539143635284715371a051a3415041403132a084a743a7a67587a3a273527387a175a154a182a1a471a371a051 box27686_19_gram1350_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031 box27686_19_gram1350_run32_eq (box27686_19_gram1350_run64_eq))

def box27686_19_gram1350 : Tree 12 := .close 77 0x409884a798b687a3a38287328261862186b996b898b661a5827321739671a6218621762132a0984086b998b661a590a3a27382732173967197419731a6218621762132a0a9409840914061a590a380a3a27382732173a0515031a62132a0a94061a587a3a27321738073a65376539143635284715371a051a3415041403132a084a743a7a67587a3a273527387a175a154a182a1a471a371a051
private theorem box27686_19_gram1350_checked : box27686_19_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1346_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1350_run (by decide +kernel)

def box27686_19_gram1346 : Tree 12 := .split 11 0x5041217363725471537140313270a07275a143717031 1 10 (149622328250007) box27686_19_gram1347 box27686_19_gram1350
private theorem box27686_19_gram1346_checked : box27686_19_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1345_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1346_run box27686_19_gram1346_left_eq box27686_19_gram1346_right_eq box27686_19_gram1347_checked box27686_19_gram1350_checked

private def box27686_19_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1345_right.bind (run row27686Orientation.signs 18 0x61a52173a6537653635232a0a273527363725371327087a3a073a07275a1a37143717031))).map Grid.toRows)
private def box27686_19_gram1351_run0 : Option (Grid 12) := box27686_19_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1351_run0_eq : (box27686_19_gram1345_right.bind (run row27686Orientation.signs 18 0x61a52173a6537653635232a0a273527363725371327087a3a073a07275a1a37143717031)) = box27686_19_gram1351_run0 := by decide +kernel

private theorem box27686_19_gram1351_run : box27686_19_gram1345_right.bind (run row27686Orientation.signs 18 0x61a52173a6537653635232a0a273527363725371327087a3a073a07275a1a37143717031) = box27686_19_gram1351_run0 :=
  box27686_19_gram1351_run0_eq

private def box27686_19_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1351_run0 0 0 1 10 (149622328250007) false).map Grid.toRows)
private def box27686_19_gram1351_left : Option (Grid 12) := box27686_19_gram1351_leftRows.map Grid.ofRows
private theorem box27686_19_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1351_run0 0 0 1 10 (149622328250007) false = box27686_19_gram1351_left := by decide +kernel

private def box27686_19_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1351_run0 0 0 1 10 (149622328250007) true).map Grid.toRows)
private def box27686_19_gram1351_right : Option (Grid 12) := box27686_19_gram1351_rightRows.map Grid.ofRows
private theorem box27686_19_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1351_run0 0 0 1 10 (149622328250007) true = box27686_19_gram1351_right := by decide +kernel

private def box27686_19_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1351_left.bind (run row27686Orientation.signs 29 0x61a5a621a273217382a132a0a94061a590a3a273a62132a0a940a273217332a090a3a273a05170515031a9405371403143a7507387a175a1a471))).map Grid.toRows)
private def box27686_19_gram1352_run0 : Option (Grid 12) := box27686_19_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1352_run0_eq : (box27686_19_gram1351_left.bind (run row27686Orientation.signs 29 0x61a5a621a273217382a132a0a94061a590a3a273a62132a0a940a273217332a090a3a273a05170515031a9405371403143a7507387a175a1a471)) = box27686_19_gram1352_run0 := by decide +kernel

private theorem box27686_19_gram1352_run : box27686_19_gram1351_left.bind (run row27686Orientation.signs 29 0x61a5a621a273217382a132a0a94061a590a3a273a62132a0a940a273217332a090a3a273a05170515031a9405371403143a7507387a175a1a471) = box27686_19_gram1352_run0 :=
  box27686_19_gram1352_run0_eq

private def box27686_19_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1352_run0 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1352_left : Option (Grid 12) := box27686_19_gram1352_leftRows.map Grid.ofRows
private theorem box27686_19_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1352_run0 0 0 3 7 (46907084466528) false = box27686_19_gram1352_left := by decide +kernel

private def box27686_19_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1352_run0 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1352_right : Option (Grid 12) := box27686_19_gram1352_rightRows.map Grid.ofRows
private theorem box27686_19_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1352_run0 0 0 3 7 (46907084466528) true = box27686_19_gram1352_right := by decide +kernel

private def box27686_19_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1352_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762186b998b661a58273217382a196719731a6218621762132a09840914090a3a273827321738073403132a0a94084a743a787a3a273a0739143a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1353_run0 : Option (Grid 12) := box27686_19_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1353_run0_eq : (box27686_19_gram1352_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967163718621762186b998b661a58273217382a196719731a6218621762132a09840914090a3a273827321738073403132a0a94084a743a787a3a273a0739143a072a37143717031)) = box27686_19_gram1353_run0 := by decide +kernel

private def box27686_19_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1353_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671637186217621))).map Grid.toRows)
private def box27686_19_gram1353_run32 : Option (Grid 12) := box27686_19_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1353_run32_eq : (box27686_19_gram1353_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671637186217621)) = box27686_19_gram1353_run32 := by decide +kernel

private theorem box27686_19_gram1353_run : box27686_19_gram1352_left.bind (run row27686Orientation.signs 40 0x63b996b8b39898b6967163718621762186b998b661a58273217382a196719731a6218621762132a09840914090a3a273827321738073403132a0a94084a743a787a3a273a0739143a072a37143717031) = box27686_19_gram1353_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b6967163718621762186b998b661a58273217382a196719731a6218621762132a09840914090a3a273827321738073403132a0a94084a743a787a3a273a0739143a072a37143717031 box27686_19_gram1353_run0_eq (box27686_19_gram1353_run32_eq)

def box27686_19_gram1353 : Tree 12 := .close 40 0x63b996b8b39898b6967163718621762186b998b661a58273217382a196719731a6218621762132a09840914090a3a273827321738073403132a0a94084a743a787a3a273a0739143a072a37143717031
private theorem box27686_19_gram1353_checked : box27686_19_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1352_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1353_run (by decide +kernel)

private def box27686_19_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1352_right.bind (run row27686Orientation.signs 32 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273827321738073914382a19671a051973150314031a6218621762132a0a9409840914084a743a787a390a3a27382732173a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1354_run0 : Option (Grid 12) := box27686_19_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1354_run0_eq : (box27686_19_gram1352_right.bind (run row27686Orientation.signs 32 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273827321738073914382a19671a051973150314031a6218621762132a0a9409840914084a743a787a390a3a27382732173a07380739143a072a371537143717031)) = box27686_19_gram1354_run0 := by decide +kernel

private def box27686_19_gram1354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1354_run0.bind (run row27686Orientation.signs 32 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273))).map Grid.toRows)
private def box27686_19_gram1354_run32 : Option (Grid 12) := box27686_19_gram1354_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1354_run32_eq : (box27686_19_gram1354_run0.bind (run row27686Orientation.signs 32 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273)) = box27686_19_gram1354_run32 := by decide +kernel

private def box27686_19_gram1354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1354_run32.bind (run row27686Orientation.signs 5 0x7165617476a375a36493))).map Grid.toRows)
private def box27686_19_gram1354_run64 : Option (Grid 12) := box27686_19_gram1354_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1354_run64_eq : (box27686_19_gram1354_run32.bind (run row27686Orientation.signs 5 0x7165617476a375a36493)) = box27686_19_gram1354_run64 := by decide +kernel

private theorem box27686_19_gram1354_run : box27686_19_gram1352_right.bind (run row27686Orientation.signs 69 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273827321738073914382a19671a051973150314031a6218621762132a0a9409840914084a743a787a390a3a27382732173a07380739143a072a371537143717031) = box27686_19_gram1354_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273827321738073914382a19671a051973150314031a6218621762132a0a9409840914084a743a787a390a3a27382732173a07380739143a072a371537143717031 box27686_19_gram1354_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273 box27686_19_gram1354_run32_eq (box27686_19_gram1354_run64_eq))

def box27686_19_gram1354 : Tree 12 := .close 69 0x7165617476a375a36493a673a653a3827632637182616431762132a086b963b996b8b39898b661a5a27382732173967164719731a6218621762132a09840914086b998b661a590a3a273827321738073914382a19671a051973150314031a6218621762132a0a9409840914084a743a787a390a3a27382732173a07380739143a072a371537143717031
private theorem box27686_19_gram1354_checked : box27686_19_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1352_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1354_run (by decide +kernel)

def box27686_19_gram1352 : Tree 12 := .split 29 0x61a5a621a273217382a132a0a94061a590a3a273a62132a0a940a273217332a090a3a273a05170515031a9405371403143a7507387a175a1a471 3 7 (46907084466528) box27686_19_gram1353 box27686_19_gram1354
private theorem box27686_19_gram1352_checked : box27686_19_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1351_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1352_run box27686_19_gram1352_left_eq box27686_19_gram1352_right_eq box27686_19_gram1353_checked box27686_19_gram1354_checked

private def box27686_19_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1351_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a721a761a590a380a3a27382732173807387a182a1a0515031a62132a0a94021a761a5a27321735073914353714031a62132a043a787a3a273a07375a1a471a371))).map Grid.toRows)
private def box27686_19_gram1355_run0 : Option (Grid 12) := box27686_19_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1355_run0_eq : (box27686_19_gram1351_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a721a761a590a380a3a27382732173807387a182a1a0515031a62132a0a94021a761a5a27321735073914353714031a62132a043a787a3a273a07375a1a471a371)) = box27686_19_gram1355_run0 := by decide +kernel

private def box27686_19_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1355_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a7))).map Grid.toRows)
private def box27686_19_gram1355_run32 : Option (Grid 12) := box27686_19_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1355_run32_eq : (box27686_19_gram1355_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a7)) = box27686_19_gram1355_run32 := by decide +kernel

private def box27686_19_gram1355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1355_run32.bind (run row27686Orientation.signs 2 0x64316490))).map Grid.toRows)
private def box27686_19_gram1355_run64 : Option (Grid 12) := box27686_19_gram1355_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1355_run64_eq : (box27686_19_gram1355_run32.bind (run row27686Orientation.signs 2 0x64316490)) = box27686_19_gram1355_run64 := by decide +kernel

private theorem box27686_19_gram1355_run : box27686_19_gram1351_right.bind (run row27686Orientation.signs 66 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a721a761a590a380a3a27382732173807387a182a1a0515031a62132a0a94021a761a5a27321735073914353714031a62132a043a787a3a273a07375a1a471a371) = box27686_19_gram1355_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a721a761a590a380a3a27382732173807387a182a1a0515031a62132a0a94021a761a5a27321735073914353714031a62132a043a787a3a273a07375a1a471a371 box27686_19_gram1355_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a7 box27686_19_gram1355_run32_eq (box27686_19_gram1355_run64_eq))

def box27686_19_gram1355 : Tree 12 := .close 66 0x6431649063b996b8b39898b690a360726052967186217621a940984086b921a798b661a590a3a273827352732173967164719731a6218621762132a0a9409840914084a721a761a590a380a3a27382732173807387a182a1a0515031a62132a0a94021a761a5a27321735073914353714031a62132a043a787a3a273a07375a1a471a371
private theorem box27686_19_gram1355_checked : box27686_19_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1351_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1355_run (by decide +kernel)

def box27686_19_gram1351 : Tree 12 := .split 18 0x61a52173a6537653635232a0a273527363725371327087a3a073a07275a1a37143717031 1 10 (149622328250007) box27686_19_gram1352 box27686_19_gram1355
private theorem box27686_19_gram1351_checked : box27686_19_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1345_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1351_run box27686_19_gram1351_left_eq box27686_19_gram1351_right_eq box27686_19_gram1352_checked box27686_19_gram1355_checked

def box27686_19_gram1345 : Tree 12 := .split 2 0x43a7a371 1 7 (-58290243255845) box27686_19_gram1346 box27686_19_gram1351
theorem box27686_19_gram1345_checked : box27686_19_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1344_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1345_run box27686_19_gram1345_left_eq box27686_19_gram1345_right_eq box27686_19_gram1346_checked box27686_19_gram1351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
